---------------------------- MODULE UnanimeBase ----------------------------
(*
 * UnanimeBase.tla — Core safety model for `unanime-kernel`.
 *
 * Designed 1-to-1 with `unanime-kernel::step` and EPR-friendly per-server maps
 * so the SAME specification drives:
 *   1. Bounded TLC 2.20 model checking (positive + 5 negative controls)
 *   2. Execution trace validation (`UnanimeTrace.tla`)
 *   3. Unbounded Veil 2.0 / TLAPS safety proofs
 *
 * Models:
 *   - Explicit Persisted vs Volatile state split + PersistAck barrier (Rule P1)
 *   - Forward-before-leader-sync + strict self-match discipline (Rules P2-P4)
 *   - Disjoint-term ownership (t % N == node_id) + Log Completeness
 *   - LeaseGuard Mode A bounded-uncertainty read leases + Limbo-region guard
 *   - CTRL storage corruption + non-truncation + quorum_nack_prepare + peer repair
 *)
EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS
    Servers,              \* e.g., {1, 2, 3}
    Keys,                 \* e.g., {1, 2}
    Values,               \* e.g., {1, 2}
    MaxTerm,              \* e.g., 4
    MaxLogLen,            \* e.g., 3
    MaxClock,             \* e.g., 6
    LeaseDelta,           \* e.g., 2
    MaxCorrupt,           \* e.g., 1

    \* Reaching negative-control mutant switches (ALL FALSE in positive configs)
    BugUnsyncedVote,      \* NC1 (etcd#551): send RequestVote before HardState PersistAck
    BugTruncateCorrupt,   \* NC2 (CTRL): truncate corrupt tail on crash/recovery & vote
    BugSkipCommitDeferral,\* NC3 (LeaseGuard): skip prior-term commit deferral Delta
    BugIgnoreLimbo,       \* NC4 (LeaseGuard): read key touched in limbo region
    BugSelfCountBeforeSync\* NC6 (etcd#12257): leader counts unsynced entry toward quorum

VARIABLES
    \* --- Durable state (4-copy superblock + 2-ring WAL) ---
    persTerm,             \* [Servers -> 0..MaxTerm]
    persVotedFor,         \* [Servers -> Servers \cup {0}]
    persLog,              \* [Servers -> Seq([term, key, val, ts])]
    faultySlots,          \* [Servers -> SUBSET (1..MaxLogLen)] (CTRL .faulty markers)

    \* --- Volatile state (reset on Crash) ---
    volTerm,              \* [Servers -> 0..MaxTerm]
    volVotedFor,          \* [Servers -> Servers \cup {0}]
    volLog,               \* [Servers -> Seq([term, key, val, ts])]
    role,                 \* [Servers -> {"Follower", "Candidate", "Leader"}]
    commitIndex,          \* [Servers -> 0..MaxLogLen]
    matchIndex,           \* [Servers -> [Servers -> 0..MaxLogLen]]
    votesGranted,         \* [Servers -> SUBSET Servers]
    pendingVoteReqs,      \* [Servers -> SUBSET [term, lastLogTerm, lastLogIdx]]

    \* --- Network, clock, & ghost verification state ---
    messages,             \* Set of in-flight RPC records
    clock,                \* Global true time 1..MaxClock (Mode A exact-bound abstraction)
    corruptBudget,        \* Remaining storage faults 0..MaxCorrupt
    committedEntries,     \* Ghost: set of [idx, term, key, val] ever committed
    latestRead            \* Ghost: [Keys -> [idx, val]] highest committed write ever read

vars == <<persTerm, persVotedFor, persLog, faultySlots,
          volTerm, volVotedFor, volLog, role, commitIndex, matchIndex,
          votesGranted, pendingVoteReqs,
          messages, clock, corruptBudget, committedEntries, latestRead>>

\* ---------------------------------------------------------------------------
\* Helpers
\* ---------------------------------------------------------------------------

N == Cardinality(Servers)
Quorum(Q) == 2 * Cardinality(Q) > N

\* Entry term/index helpers (safe against empty logs)
LogLastIdx(lg) == Len(lg)
LogLastTerm(lg) == IF Len(lg) = 0 THEN 0 ELSE lg[Len(lg)].term

\* Standard Raft log-completeness comparison: (t1, i1) >= (t2, i2)
LogAtLeastAsUpToDate(t1, i1, t2, i2) ==
    (t1 > t2) \/ (t1 = t2 /\ i1 >= i2)

\* Highest intact (non-faulty) prefix index for voting/log claims
\* Under CTRL, a replica with a faulty slot at/above its head cannot pretend it
\* lacks that slot (it refuses to vote or truncate until repaired).
HasFaultyUncommitted(s) ==
    \E idx \in faultySlots[s] : idx > commitIndex[s]

\* Last index of any entry in volLog[s] from a term strictly less than volTerm[s]
PriorTermIndices(s) ==
    { idx \in 1..Len(volLog[s]) : volLog[s][idx].term < volTerm[s] }

LastPriorTermIdx(s) ==
    IF PriorTermIndices(s) = {} THEN 0
    ELSE CHOOSE m \in PriorTermIndices(s) : \A j \in PriorTermIndices(s) : m >= j

\* Max timestamp across ALL prior-term entries (LeaseGuard §3.2)
MaxPriorTermTs(s) ==
    IF PriorTermIndices(s) = {} THEN 0
    ELSE CHOOSE t \in { volLog[s][j].ts : j \in PriorTermIndices(s) } :
         \A j \in PriorTermIndices(s) : t >= volLog[s][j].ts

\* Limbo region: entries in (commitIndex[s], LastPriorTermIdx(s)]
LimboKeys(s) ==
    { volLog[s][j].key : j \in (commitIndex[s] + 1)..LastPriorTermIdx(s) }

\* Value of key k at index `upto` in log `lg` (0 if never written)
KeyValAt(lg, upto, k) ==
    LET matching == { j \in 1..upto : j <= Len(lg) /\ lg[j].key = k }
    IN IF matching = {} THEN [idx |-> 0, val |-> 0]
       ELSE LET m == CHOOSE x \in matching : \A y \in matching : x >= y
            IN [idx |-> m, val |-> lg[m].val]

\* Max committed entry for key k across ghost committedEntries
MaxCommittedForKey(k) ==
    LET matching == { e \in committedEntries : e.key = k }
    IN IF matching = {} THEN [idx |-> 0, val |-> 0]
       ELSE LET m == CHOOSE e \in matching : \A f \in matching : e.idx >= f.idx
            IN [idx |-> m.idx, val |-> m.val]

\* Disjoint term ownership: server s uses terms t with ((t - 1) % N) + 1 = s
OwnsTerm(s, t) ==
    (t >= 1) /\ (t <= MaxTerm) /\ (((t - 1) % N) + 1 = s)

NextOwnedTerm(s, base) ==
    LET cand == { t \in (base + 1)..MaxTerm : OwnsTerm(s, t) }
    IN IF cand = {} THEN 0
       ELSE CHOOSE m \in cand : \A t \in cand : m <= t

\* ---------------------------------------------------------------------------
\* Initial State
\* ---------------------------------------------------------------------------

Init ==
    /\ persTerm = [s \in Servers |-> 0]
    /\ persVotedFor = [s \in Servers |-> 0]
    /\ persLog = [s \in Servers |-> <<>>]
    /\ faultySlots = [s \in Servers |-> {}]
    /\ volTerm = [s \in Servers |-> 0]
    /\ volVotedFor = [s \in Servers |-> 0]
    /\ volLog = [s \in Servers |-> <<>>]
    /\ role = [s \in Servers |-> "Follower"]
    /\ commitIndex = [s \in Servers |-> 0]
    /\ matchIndex = [s \in Servers |-> [p \in Servers |-> 0]]
    /\ votesGranted = [s \in Servers |-> {}]
    /\ pendingVoteReqs = [s \in Servers |-> {}]
    /\ messages = {}
    /\ clock = 1
    /\ corruptBudget = MaxCorrupt
    /\ committedEntries = {}
    /\ latestRead = [k \in Keys |-> [idx |-> 0, val |-> 0]]

\* ---------------------------------------------------------------------------
\* Actions (1-to-1 with unanime-kernel::step)
\* ---------------------------------------------------------------------------

\* 1. StartElection: stage disjoint owned term & self-vote.
\*    Rule P1: RequestVote MUST wait in pendingVoteReqs until PersistHardState,
\*    EXCEPT when BugUnsyncedVote = TRUE (NC1: reproduces etcd#551!).
StartElection(s) ==
    /\ ~HasFaultyUncommitted(s)
    /\ LET nextT == NextOwnedTerm(s, volTerm[s])
       IN /\ nextT > 0
          /\ volTerm' = [volTerm EXCEPT ![s] = nextT]
          /\ volVotedFor' = [volVotedFor EXCEPT ![s] = s]
          /\ role' = [role EXCEPT ![s] = "Candidate"]
          /\ votesGranted' = [votesGranted EXCEPT ![s] = {s}]
          /\ volLog' = [volLog EXCEPT ![s] = persLog[s]]
          /\ LET req == [type |-> "VoteReq", from |-> s, term |-> nextT,
                         lastLogTerm |-> LogLastTerm(persLog[s]),
                         lastLogIdx |-> LogLastIdx(persLog[s])]
             IN IF BugUnsyncedVote THEN
                    /\ messages' = messages \cup {req}
                    /\ pendingVoteReqs' = pendingVoteReqs
                ELSE
                    /\ pendingVoteReqs' = [pendingVoteReqs EXCEPT ![s] = @ \cup {req}]
                    /\ messages' = messages
    /\ UNCHANGED <<persTerm, persVotedFor, persLog, faultySlots,
                   commitIndex, matchIndex,
                   clock, corruptBudget, committedEntries, latestRead>>

\* 2. PersistHardState (4-copy superblock PersistAck): flushes staged term/vote
\*    and releases any held VoteReq messages.
PersistHardState(s) ==
    /\ (persTerm[s] < volTerm[s]) \/ (persTerm[s] = volTerm[s] /\ persVotedFor[s] # volVotedFor[s])
    /\ persTerm' = [persTerm EXCEPT ![s] = volTerm[s]]
    /\ persVotedFor' = [persVotedFor EXCEPT ![s] = volVotedFor[s]]
    /\ messages' = messages \cup pendingVoteReqs[s]
    /\ pendingVoteReqs' = [pendingVoteReqs EXCEPT ![s] = {}]
    /\ UNCHANGED <<persLog, faultySlots, volTerm, volVotedFor, volLog, role,
                   commitIndex, matchIndex, votesGranted,
                   clock, corruptBudget, committedEntries, latestRead>>

\* 3. HandleVoteReq: voter persists HardState atomically before sending VoteResp
\*    (CTRL: refuses to vote if it holds un-repaired faulty uncommitted slots).
HandleVoteReq(s, m) ==
    /\ m \in messages
    /\ m.type = "VoteReq"
    /\ m.from # s
    /\ ~HasFaultyUncommitted(s)
    /\ m.term >= volTerm[s]
    /\ LET newTerm == m.term
           alreadyVotedOther == (m.term = volTerm[s]) /\ (volVotedFor[s] # 0) /\ (volVotedFor[s] # m.from)
           upToDate == LogAtLeastAsUpToDate(m.lastLogTerm, m.lastLogIdx,
                                            LogLastTerm(persLog[s]), LogLastIdx(persLog[s]))
           grant == (~alreadyVotedOther) /\ upToDate
           newVote == IF grant THEN m.from
                      ELSE IF m.term > volTerm[s] THEN 0
                      ELSE volVotedFor[s]
       IN /\ persTerm' = [persTerm EXCEPT ![s] = newTerm]
          /\ persVotedFor' = [persVotedFor EXCEPT ![s] = newVote]
          /\ volTerm' = [volTerm EXCEPT ![s] = newTerm]
          /\ volVotedFor' = [volVotedFor EXCEPT ![s] = newVote]
          /\ role' = IF m.term > volTerm[s] THEN [role EXCEPT ![s] = "Follower"] ELSE role
          /\ pendingVoteReqs' = IF m.term > volTerm[s] THEN [pendingVoteReqs EXCEPT ![s] = {}] ELSE pendingVoteReqs
          /\ messages' = messages \cup {[type |-> "VoteResp", from |-> s, to |-> m.from,
                                         term |-> newTerm, granted |-> grant]}
    /\ UNCHANGED <<persLog, faultySlots, volLog, commitIndex, matchIndex,
                   votesGranted, clock, corruptBudget, committedEntries, latestRead>>

\* 4. HandleVoteResp: candidate tallies votes; becomes Leader on Quorum.
HandleVoteResp(s, m) ==
    /\ m \in messages
    /\ m.type = "VoteResp"
    /\ m.to = s
    /\ role[s] = "Candidate"
    /\ m.term = volTerm[s]
    /\ m.granted
    /\ LET newVotes == votesGranted[s] \cup {m.from}
       IN /\ votesGranted' = [votesGranted EXCEPT ![s] = newVotes]
          /\ IF Quorum(newVotes) THEN
                 /\ role' = [role EXCEPT ![s] = "Leader"]
                 /\ matchIndex' = [matchIndex EXCEPT ![s] =
                        [p \in Servers |-> IF p = s THEN Len(persLog[s]) ELSE 0]]
             ELSE
                 /\ role' = role
                 /\ matchIndex' = matchIndex
    /\ UNCHANGED <<persTerm, persVotedFor, persLog, faultySlots,
                   volTerm, volVotedFor, volLog, commitIndex, pendingVoteReqs,
                   messages, clock, corruptBudget, committedEntries, latestRead>>

\* 5. ProposeAndForward (Rule P2: Forward-before-leader-sync!):
\*    Requires persisted HardState == volTerm (Rule P1). Appends to volLog[s] and
\*    forwards AppendReq immediately BEFORE local WAL PersistWal(s) finishes.
\*    BugSelfCountBeforeSync (NC6): mistakenly advances matchIndex[s][s] early!
ProposeAndForward(s, k, v) ==
    /\ role[s] = "Leader"
    /\ (BugUnsyncedVote \/ persTerm[s] = volTerm[s])
    /\ Len(volLog[s]) < MaxLogLen
    /\ ~HasFaultyUncommitted(s)
    /\ LET entry == [term |-> volTerm[s], key |-> k, val |-> v, ts |-> clock]
           newIdx == Len(volLog[s]) + 1
           prevIdx == Len(volLog[s])
           prevTerm == LogLastTerm(volLog[s])
           newLog == Append(volLog[s], entry)
       IN /\ volLog' = [volLog EXCEPT ![s] = newLog]
          /\ matchIndex' = IF BugSelfCountBeforeSync
                           THEN [matchIndex EXCEPT ![s][s] = newIdx]
                           ELSE matchIndex
          /\ messages' = messages \cup {[type |-> "AppendReq", from |-> s,
                                         term |-> volTerm[s],
                                         prevIdx |-> prevIdx, prevTerm |-> prevTerm,
                                         idx |-> newIdx, entry |-> entry,
                                         leaderCommit |-> commitIndex[s]]}
    /\ UNCHANGED <<persTerm, persVotedFor, persLog, faultySlots,
                   volTerm, volVotedFor, role, commitIndex,
                   votesGranted, pendingVoteReqs,
                   clock, corruptBudget, committedEntries, latestRead>>

\* 6. ReplicateExisting (leader sends an existing volLog[s][idx] to catch up followers)
ReplicateExisting(s, idx) ==
    /\ role[s] = "Leader"
    /\ persTerm[s] = volTerm[s]
    /\ idx \in 1..Len(volLog[s])
    /\ idx \notin faultySlots[s]
    /\ LET prevIdx == idx - 1
           prevTerm == IF prevIdx = 0 THEN 0 ELSE volLog[s][prevIdx].term
       IN messages' = messages \cup {[type |-> "AppendReq", from |-> s,
                                      term |-> volTerm[s],
                                      prevIdx |-> prevIdx, prevTerm |-> prevTerm,
                                      idx |-> idx, entry |-> volLog[s][idx],
                                      leaderCommit |-> commitIndex[s]]}
    /\ UNCHANGED <<persTerm, persVotedFor, persLog, faultySlots,
                   volTerm, volVotedFor, volLog, role, commitIndex, matchIndex,
                   votesGranted, pendingVoteReqs,
                   clock, corruptBudget, committedEntries, latestRead>>

\* 7. PersistLeaderWal (Leader local WAL PersistAck: advances persLog[s] and matchIndex[s][s])
PersistLeaderWal(s) ==
    /\ role[s] = "Leader"
    /\ persTerm[s] = volTerm[s]
    /\ Len(persLog[s]) < Len(volLog[s])
    /\ LET nextIdx == Len(persLog[s]) + 1
       IN /\ persLog' = [persLog EXCEPT ![s] = Append(@, volLog[s][nextIdx])]
          /\ matchIndex' = [matchIndex EXCEPT ![s][s] = nextIdx]
    /\ UNCHANGED <<persTerm, persVotedFor, faultySlots,
                   volTerm, volVotedFor, volLog, role, commitIndex,
                   votesGranted, pendingVoteReqs,
                   messages, clock, corruptBudget, committedEntries, latestRead>>

\* 8. HandleAppendReq (Follower persists entry durably BEFORE sending AppendResp!)
HandleAppendReq(s, m) ==
    /\ m \in messages
    /\ m.type = "AppendReq"
    /\ m.from # s
    /\ m.term >= volTerm[s]
    /\ LET stepDown == m.term > volTerm[s]
           prevOk == IF m.prevIdx = 0 THEN TRUE
                     ELSE (m.prevIdx <= Len(persLog[s])
                           /\ m.prevIdx \notin faultySlots[s]
                           /\ persLog[s][m.prevIdx].term = m.prevTerm)
       IN /\ prevOk
          /\ m.idx = m.prevIdx + 1
          \* Raft Fig. 2 Rule 3 + CTRL guard: NEVER truncate suffix on a matching
          \* duplicate/reordered AppendReq! Only truncate on a term conflict.
          /\ LET alreadyMatches == (m.idx <= Len(persLog[s]))
                                   /\ (persLog[s][m.idx].term = m.entry.term)
                 truncated == IF m.prevIdx = 0 THEN <<>> ELSE SubSeq(persLog[s], 1, m.prevIdx)
                 newLog == IF alreadyMatches THEN
                               [persLog[s] EXCEPT ![m.idx] = m.entry]
                           ELSE
                               Append(truncated, m.entry)
                 newFaulty == IF alreadyMatches THEN
                                  faultySlots[s] \ {m.idx}
                              ELSE
                                  faultySlots[s] \cap (1..m.prevIdx)
             IN /\ persTerm' = [persTerm EXCEPT ![s] = m.term]
                /\ persVotedFor' = IF stepDown THEN [persVotedFor EXCEPT ![s] = 0] ELSE persVotedFor
                /\ volTerm' = [volTerm EXCEPT ![s] = m.term]
                /\ volVotedFor' = IF stepDown THEN [volVotedFor EXCEPT ![s] = 0] ELSE volVotedFor
                /\ role' = [role EXCEPT ![s] = "Follower"]
                /\ pendingVoteReqs' = IF stepDown THEN [pendingVoteReqs EXCEPT ![s] = {}] ELSE pendingVoteReqs
                /\ persLog' = [persLog EXCEPT ![s] = newLog]
                /\ volLog' = [volLog EXCEPT ![s] = newLog]
                /\ faultySlots' = [faultySlots EXCEPT ![s] = newFaulty]
                /\ LET newCommit == IF m.leaderCommit > commitIndex[s]
                                    THEN (IF m.leaderCommit < m.idx THEN m.leaderCommit ELSE m.idx)
                                    ELSE commitIndex[s]
                   IN commitIndex' = [commitIndex EXCEPT ![s] = newCommit]
                /\ messages' = messages \cup {[type |-> "AppendResp", from |-> s,
                                               to |-> m.from, term |-> m.term,
                                               matchIdx |-> m.idx]}
    /\ UNCHANGED <<matchIndex, votesGranted,
                   clock, corruptBudget, committedEntries, latestRead>>

\* 9. HandleAppendResp (Leader records durable peer matchIndex)
HandleAppendResp(s, m) ==
    /\ m \in messages
    /\ m.type = "AppendResp"
    /\ m.to = s
    /\ role[s] = "Leader"
    /\ m.term = volTerm[s]
    /\ m.matchIdx > matchIndex[s][m.from]
    /\ matchIndex' = [matchIndex EXCEPT ![s][m.from] = m.matchIdx]
    /\ UNCHANGED <<persTerm, persVotedFor, persLog, faultySlots,
                   volTerm, volVotedFor, volLog, role, commitIndex,
                   votesGranted, pendingVoteReqs,
                   messages, clock, corruptBudget, committedEntries, latestRead>>

\* 10. AdvanceCommitIndex (Rule P3 + LeaseGuard §3.2 Commit Deferral):
\*     Requires a quorum of durable matchIndex >= idx AND current-term entry at idx
\*     AND (unless BugSkipCommitDeferral) all prior-term entries older than LeaseDelta!
AdvanceCommitIndex(s, idx) ==
    /\ role[s] = "Leader"
    /\ idx > commitIndex[s]
    /\ idx <= Len(volLog[s])
    /\ volLog[s][idx].term = volTerm[s]
    /\ Quorum({ p \in Servers : matchIndex[s][p] >= idx })
    /\ (BugSkipCommitDeferral \/ PriorTermIndices(s) = {} \/ (MaxPriorTermTs(s) + LeaseDelta < clock))
    /\ commitIndex' = [commitIndex EXCEPT ![s] = idx]
    /\ committedEntries' = committedEntries \cup
           { [idx |-> j, term |-> volLog[s][j].term,
              key |-> volLog[s][j].key, val |-> volLog[s][j].val] : j \in (commitIndex[s] + 1)..idx }
    /\ UNCHANGED <<persTerm, persVotedFor, persLog, faultySlots,
                   volTerm, volVotedFor, volLog, role, matchIndex,
                   votesGranted, pendingVoteReqs,
                   messages, clock, corruptBudget, latestRead>>

\* 11. LeaseGuardRead (0-RTT linearizable leader read + Limbo-region guard):
\*     Any node thinking it is Leader (even a deposed/partitioned one!) may serve
\*     a 0-RTT read if its latest committed entry has ts + LeaseDelta >= clock
\*     AND (if not yet committed in own term) key k is NOT in LimboKeys(s)!
LeaseGuardRead(s, k) ==
    /\ role[s] = "Leader"
    /\ commitIndex[s] > 0
    /\ commitIndex[s] <= Len(volLog[s])
    /\ volLog[s][commitIndex[s]].ts + LeaseDelta >= clock
    /\ (BugIgnoreLimbo \/ (volLog[s][commitIndex[s]].term = volTerm[s]) \/ (k \notin LimboKeys(s)))
    /\ LET res == KeyValAt(volLog[s], commitIndex[s], k)
       IN latestRead' = [latestRead EXCEPT ![k] =
              IF res.idx >= latestRead[k].idx THEN res ELSE latestRead[k]]
    /\ UNCHANGED <<persTerm, persVotedFor, persLog, faultySlots,
                   volTerm, volVotedFor, volLog, role, commitIndex, matchIndex,
                   votesGranted, pendingVoteReqs,
                   messages, clock, corruptBudget, committedEntries>>

\* 12. CrashAndRestart (loses all volatile state; reloads from PersistedState):
\*     Notice: if BugUnsyncedVote emitted VoteReq before PersistHardState, restart
\*     restores older persTerm/persVotedFor!
CrashAndRestart(s) ==
    /\ volTerm' = [volTerm EXCEPT ![s] = persTerm[s]]
    /\ volVotedFor' = [volVotedFor EXCEPT ![s] = persVotedFor[s]]
    /\ volLog' = [volLog EXCEPT ![s] = persLog[s]]
    /\ role' = [role EXCEPT ![s] = "Follower"]
    /\ commitIndex' = [commitIndex EXCEPT ![s] = 0]
    /\ matchIndex' = [matchIndex EXCEPT ![s] = [p \in Servers |-> 0]]
    /\ votesGranted' = [votesGranted EXCEPT ![s] = {}]
    /\ pendingVoteReqs' = [pendingVoteReqs EXCEPT ![s] = {}]
    /\ UNCHANGED <<persTerm, persVotedFor, persLog, faultySlots,
                   messages, clock, corruptBudget, committedEntries, latestRead>>

\* 13. CorruptDiskSlot (CTRL storage fault):
\*     Corrupts a durable WAL slot on follower/restarted node s.
\*     - Under CTRL (BugTruncateCorrupt = FALSE): marks slot `.faulty` (non-voting, non-truncating).
\*     - Under NC2 (BugTruncateCorrupt = TRUE): naively truncates tail and lets s keep voting!
CorruptDiskSlot(s, idx) ==
    /\ corruptBudget > 0
    /\ idx \in 1..Len(persLog[s])
    /\ idx \notin faultySlots[s]
    /\ corruptBudget' = corruptBudget - 1
    /\ IF BugTruncateCorrupt /\ idx = Len(persLog[s]) THEN
           /\ persLog' = [persLog EXCEPT ![s] = IF idx = 1 THEN <<>> ELSE SubSeq(@, 1, idx - 1)]
           /\ volLog' = [volLog EXCEPT ![s] = IF idx = 1 THEN <<>> ELSE SubSeq(persLog[s], 1, idx - 1)]
           /\ faultySlots' = faultySlots
           /\ role' = [role EXCEPT ![s] = "Follower"]
           /\ commitIndex' = [commitIndex EXCEPT ![s] = IF @ >= idx THEN idx - 1 ELSE @]
       ELSE
           /\ faultySlots' = [faultySlots EXCEPT ![s] = @ \cup {idx}]
           /\ persLog' = persLog
           /\ volLog' = volLog
           /\ role' = role
           /\ commitIndex' = commitIndex
    /\ UNCHANGED <<persTerm, persVotedFor, volTerm, volVotedFor, matchIndex,
                   votesGranted, pendingVoteReqs, messages, clock,
                   committedEntries, latestRead>>

\* 14. CtrlRepairFromPeer: replica s repairs a `.faulty` slot idx from an intact
\*     healthy peer p whose entry at idx is non-faulty (hash-chain verified).
CtrlRepairFromPeer(s, p, idx) ==
    /\ p # s
    /\ idx \in faultySlots[s]
    /\ idx <= Len(persLog[p])
    /\ idx \notin faultySlots[p]
    /\ persLog[p][idx].term = persLog[s][idx].term
    /\ persLog' = [persLog EXCEPT ![s][idx] = persLog[p][idx]]
    /\ volLog' = IF idx <= Len(volLog[s])
                 THEN [volLog EXCEPT ![s][idx] = persLog[p][idx]]
                 ELSE volLog
    /\ faultySlots' = [faultySlots EXCEPT ![s] = @ \ {idx}]
    /\ UNCHANGED <<persTerm, persVotedFor, volTerm, volVotedFor, role,
                   commitIndex, matchIndex, votesGranted, pendingVoteReqs,
                   messages, clock, corruptBudget, committedEntries, latestRead>>

\* 15. TickClock: advances bounded global clock
TickClock ==
    /\ clock < MaxClock
    /\ clock' = clock + 1
    /\ UNCHANGED <<persTerm, persVotedFor, persLog, faultySlots,
                   volTerm, volVotedFor, volLog, role, commitIndex, matchIndex,
                   votesGranted, pendingVoteReqs,
                   messages, corruptBudget, committedEntries, latestRead>>

\* ---------------------------------------------------------------------------
\* Next-State Relation
\* ---------------------------------------------------------------------------

Next ==
    \/ \E s \in Servers : StartElection(s)
    \/ \E s \in Servers : PersistHardState(s)
    \/ \E s \in Servers, m \in messages : HandleVoteReq(s, m)
    \/ \E s \in Servers, m \in messages : HandleVoteResp(s, m)
    \/ \E s \in Servers, k \in Keys, v \in Values : ProposeAndForward(s, k, v)
    \/ \E s \in Servers, idx \in 1..MaxLogLen : ReplicateExisting(s, idx)
    \/ \E s \in Servers : PersistLeaderWal(s)
    \/ \E s \in Servers, m \in messages : HandleAppendReq(s, m)
    \/ \E s \in Servers, m \in messages : HandleAppendResp(s, m)
    \/ \E s \in Servers, idx \in 1..MaxLogLen : AdvanceCommitIndex(s, idx)
    \/ \E s \in Servers, k \in Keys : LeaseGuardRead(s, k)
    \/ \E s \in Servers : CrashAndRestart(s)
    \/ \E s \in Servers, idx \in 1..MaxLogLen : CorruptDiskSlot(s, idx)
    \/ \E s \in Servers, p \in Servers, idx \in 1..MaxLogLen : CtrlRepairFromPeer(s, p, idx)
    \/ TickClock

Spec == Init /\ [][Next]_vars

\* ---------------------------------------------------------------------------
\* Safety Invariants
\* ---------------------------------------------------------------------------

\* 1. At most one Leader per term
ElectionSafety ==
    \A s1, s2 \in Servers :
        (role[s1] = "Leader" /\ role[s2] = "Leader" /\ volTerm[s1] = volTerm[s2]) => s1 = s2

\* 2. State Machine Safety: no two committed entries at the same index differ
StateMachineSafety ==
    \A e1, e2 \in committedEntries :
        e1.idx = e2.idx => (e1.term = e2.term /\ e1.key = e2.key /\ e1.val = e2.val)

\* 3. Log Matching: identical (idx, term) implies identical entry and prefix
LogMatching ==
    \A s1, s2 \in Servers :
        \A idx \in 1..MaxLogLen :
            (idx <= Len(persLog[s1]) /\ idx <= Len(persLog[s2])
             /\ idx \notin faultySlots[s1] /\ idx \notin faultySlots[s2]
             /\ persLog[s1][idx].term = persLog[s2][idx].term)
            => (persLog[s1][idx].key = persLog[s2][idx].key
                /\ persLog[s1][idx].val = persLog[s2][idx].val)

\* 4. CTRL + Forward-Before-Sync Durability: every committed entry is durably
\*    held intact on at least one non-faulty replica (given <= MaxCorrupt < f+1)!
CtrlNoCommittedLoss ==
    \A e \in committedEntries :
        \E s \in Servers :
            /\ e.idx <= Len(persLog[s])
            /\ e.idx \notin faultySlots[s]
            /\ persLog[s][e.idx].term = e.term
            /\ persLog[s][e.idx].key = e.key
            /\ persLog[s][e.idx].val = e.val

\* 5. LeaseGuard Linearizability:
\*    (a) A read never observes an uncommitted value, and
\*    (b) Once a read observes a committed write at `latestRead[k]`, no leader
\*        serving a subsequent 0-RTT read may return an older committed write,
\*        AND any currently authorized 0-RTT leader read cannot be strictly
\*        stale behind an already-committed newer write to key k!
LinearizableLeaseReads ==
    \A s \in Servers, k \in Keys :
        (role[s] = "Leader"
         /\ commitIndex[s] > 0
         /\ commitIndex[s] <= Len(volLog[s])
         /\ volLog[s][commitIndex[s]].ts + LeaseDelta >= clock
         /\ (BugIgnoreLimbo \/ volLog[s][commitIndex[s]].term = volTerm[s] \/ k \notin LimboKeys(s)))
        => (KeyValAt(volLog[s], commitIndex[s], k) = MaxCommittedForKey(k))

Safety ==
    /\ ElectionSafety
    /\ StateMachineSafety
    /\ LogMatching
    /\ CtrlNoCommittedLoss
    /\ LinearizableLeaseReads

=============================================================================
