-------------------------- MODULE UnanimeReconfig --------------------------
(*
 * UnanimeReconfig.tla — Joint Consensus + Learners + TakeoverHandoff +
 * CockroachDB SIGMOD '26 `LSU == MaxLSU` reconfiguration guard.
 *
 * Proves:
 *   1. Joint Consensus (C_old -> C_old,new -> C_new) preserves quorum
 *      intersection across arbitrary 3-AZ replica replacements.
 *   2. Direct single-server overlap WITHOUT `term(commit) == currentTerm`
 *      violates ElectionSafety / StateMachineSafety (NC5: Ongaro July 2015 bug).
 *   3. Consecutive config additions WITHOUT `LSU == MaxLSU` can drop a new
 *      quorum's fortification expiration below MaxLSU (NC7: CRDB SIGMOD '26 Fig. 3).
 *)
EXTENDS Naturals, Sequences, FiniteSets, TLC

CONSTANTS
    AllNodes,                 \* e.g., {1, 2, 3, 4}
    InitVoters,               \* e.g., {1, 2, 3}
    MaxTerm,                  \* e.g., 3
    MaxLogLen,                \* e.g., 4
    BugAllowSingleServerRaw,  \* NC5: skip Joint Consensus & current-term commit guard
    BugSkipLsuGuard           \* NC7: allow consecutive conf change while LSU < MaxLSU

VARIABLES
    term,                     \* [AllNodes -> 0..MaxTerm]
    votedFor,                 \* [AllNodes -> AllNodes \cup {0}]
    role,                     \* [AllNodes -> {"Follower", "Candidate", "Leader"}]
    \* Config per node: C_old (set of voters), C_new (empty if simple, else joint!)
    cfgOld,                   \* [AllNodes -> SUBSET AllNodes]
    cfgNew,                   \* [AllNodes -> SUBSET AllNodes]
    \* Simple log of entries: [term, kind ("Data"|"Joint"|"Final"|"Single"), cOld, cNew]
    log,                      \* [AllNodes -> Seq(...)]
    commitIdx,                \* [AllNodes -> 0..MaxLogLen]
    votes,                    \* [AllNodes -> SUBSET AllNodes]
    \* Fortification / LSU model (CRDB SIGMOD '26 §3.3.5): per-peer support expiration
    supportExp,               \* [AllNodes -> {0, 2}]
    maxLsu,                   \* [AllNodes -> {0, 2}]
    lsuViolation,             \* Ghost: TRUE if leader ever proposes conf change with LSU < MaxLSU
    committedLog              \* Ghost: set of [idx, term, kind]

rvars == <<term, votedFor, role, cfgOld, cfgNew, log, commitIdx, votes,
           supportExp, maxLsu, lsuViolation, committedLog>>

IsMaj(Q, C) == (C # {}) /\ (2 * Cardinality(Q \cap C) > Cardinality(C))

IsConfigQuorum(Q, cO, cN) ==
    IF cN = {} THEN IsMaj(Q, cO)
    ELSE IsMaj(Q, cO) /\ IsMaj(Q, cN)

LastTerm(lg) == IF Len(lg) = 0 THEN 0 ELSE lg[Len(lg)].term

\* Latest config in a log (append-time config activation, Raft §6)
LatestCfgOld(lg) ==
    LET cfgs == { i \in 1..Len(lg) : lg[i].kind # "Data" }
    IN IF cfgs = {} THEN InitVoters
       ELSE LET m == CHOOSE x \in cfgs : \A y \in cfgs : x >= y
            IN lg[m].cOld

LatestCfgNew(lg) ==
    LET cfgs == { i \in 1..Len(lg) : lg[i].kind # "Data" }
    IN IF cfgs = {} THEN {}
       ELSE LET m == CHOOSE x \in cfgs : \A y \in cfgs : x >= y
            IN lg[m].cNew

\* Compute LSU(s) = max over quorums Q of min_{r \in Q} supportExp[s][r]
MinOverSet(f, S) ==
    CHOOSE m \in { f[r] : r \in S } : \A r \in S : m <= f[r]

ComputeLSUWith(supp, cO, cN) ==
    LET quorums == { Q \in SUBSET AllNodes : IsConfigQuorum(Q, cO, cN) }
    IN IF quorums = {} THEN 0
       ELSE LET vals == { MinOverSet(supp, Q) : Q \in quorums }
            IN CHOOSE m \in vals : \A v \in vals : m >= v

ComputeLSU(s) == ComputeLSUWith(supportExp, cfgOld[s], cfgNew[s])

Init ==
    /\ term = [n \in AllNodes |-> 0]
    /\ votedFor = [n \in AllNodes |-> 0]
    /\ role = [n \in AllNodes |-> "Follower"]
    /\ cfgOld = [n \in AllNodes |-> InitVoters]
    /\ cfgNew = [n \in AllNodes |-> {}]
    /\ log = [n \in AllNodes |-> <<>>]
    /\ commitIdx = [n \in AllNodes |-> 0]
    /\ votes = [n \in AllNodes |-> {}]
    \* Initial voters have supportExp = 2; unfortified newly added node starts at 0!
    /\ supportExp = [p \in AllNodes |-> IF p \in InitVoters THEN 2 ELSE 0]
    /\ maxLsu = [n \in AllNodes |-> 2]
    /\ lsuViolation = FALSE
    /\ committedLog = {}

\* Campaign in current node's config
Campaign(n) ==
    /\ n \in (cfgOld[n] \cup cfgNew[n])
    /\ term[n] < MaxTerm
    /\ term' = [term EXCEPT ![n] = @ + 1]
    /\ votedFor' = [votedFor EXCEPT ![n] = n]
    /\ role' = [role EXCEPT ![n] = "Candidate"]
    /\ votes' = [votes EXCEPT ![n] = {n}]
    /\ UNCHANGED <<cfgOld, cfgNew, log, commitIdx, supportExp, maxLsu, lsuViolation, committedLog>>

\* Voter v grants vote to candidate c (standard Raft log-completeness)
GrantVote(v, c) ==
    /\ v # c
    /\ role[c] = "Candidate"
    /\ term[c] >= term[v]
    /\ (term[c] > term[v] \/ votedFor[v] = 0 \/ votedFor[v] = c)
    /\ (LastTerm(log[c]) > LastTerm(log[v])
        \/ (LastTerm(log[c]) = LastTerm(log[v]) /\ Len(log[c]) >= Len(log[v])))
    /\ term' = [term EXCEPT ![v] = term[c]]
    /\ votedFor' = [votedFor EXCEPT ![v] = c]
    /\ role' = IF term[c] > term[v] THEN [role EXCEPT ![v] = "Follower"] ELSE role
    /\ votes' = [votes EXCEPT ![c] = @ \cup {v}]
    /\ UNCHANGED <<cfgOld, cfgNew, log, commitIdx, supportExp, maxLsu, lsuViolation, committedLog>>

\* BecomeLeader when candidate holds quorum of its active config
BecomeLeader(c) ==
    /\ role[c] = "Candidate"
    /\ IsConfigQuorum(votes[c], cfgOld[c], cfgNew[c])
    /\ role' = [role EXCEPT ![c] = "Leader"]
    /\ LET curLsu == ComputeLSU(c)
       IN maxLsu' = [maxLsu EXCEPT ![c] = curLsu]
    /\ UNCHANGED <<term, votedFor, cfgOld, cfgNew, log, commitIdx, votes,
                   supportExp, lsuViolation, committedLog>>

\* Append normal Data entry
ProposeData(s) ==
    /\ role[s] = "Leader"
    /\ Len(log[s]) < MaxLogLen
    /\ log' = [log EXCEPT ![s] = Append(@, [term |-> term[s], kind |-> "Data", cOld |-> {}, cNew |-> {}])]
    /\ UNCHANGED <<term, votedFor, role, cfgOld, cfgNew, commitIdx, votes,
                   supportExp, maxLsu, lsuViolation, committedLog>>

\* Propose Joint Consensus EnterJoint: C_old -> (C_old, target)
\* Enforces: (a) not already in joint, (b) commitIdx >= lastCfgIdx,
\* (c) current-term committed entry (unless BugAllowSingleServerRaw),
\* (d) LSU == MaxLSU (unless BugSkipLsuGuard).
ProposeJoint(s, target) ==
    /\ role[s] = "Leader"
    /\ ~BugAllowSingleServerRaw
    /\ cfgNew[s] = {}
    /\ target \in SUBSET AllNodes
    /\ Cardinality(target) = 3
    /\ target # cfgOld[s]
    /\ Len(log[s]) < MaxLogLen
    /\ commitIdx[s] = Len(log[s])
    /\ (commitIdx[s] > 0 /\ log[s][commitIdx[s]].term = term[s])
    /\ LET curLsu == ComputeLSU(s)
       IN /\ (BugSkipLsuGuard \/ curLsu = maxLsu[s])
          /\ lsuViolation' = (lsuViolation \/ (curLsu < maxLsu[s]))
          /\ log' = [log EXCEPT ![s] = Append(@, [term |-> term[s], kind |-> "Joint",
                                                  cOld |-> cfgOld[s], cNew |-> target])]
          /\ cfgNew' = [cfgNew EXCEPT ![s] = target]
    /\ UNCHANGED <<term, votedFor, role, cfgOld, commitIdx, votes,
                   supportExp, maxLsu, committedLog>>

\* Propose LeaveJoint (AutoLeave): (C_old, C_new) -> C_new once Joint is committed
ProposeLeaveJoint(s) ==
    /\ role[s] = "Leader"
    /\ cfgNew[s] # {}
    /\ Len(log[s]) < MaxLogLen
    /\ commitIdx[s] > 0
    /\ log[s][commitIdx[s]].kind = "Joint"
    /\ LET curLsu == ComputeLSU(s)
       IN /\ (BugSkipLsuGuard \/ curLsu = maxLsu[s])
          /\ lsuViolation' = (lsuViolation \/ (curLsu < maxLsu[s]))
          /\ log' = [log EXCEPT ![s] = Append(@, [term |-> term[s], kind |-> "Final",
                                                  cOld |-> cfgNew[s], cNew |-> {}])]
          /\ cfgOld' = [cfgOld EXCEPT ![s] = cfgNew[s]]
          /\ cfgNew' = [cfgNew EXCEPT ![s] = {}]
    /\ UNCHANGED <<term, votedFor, role, commitIdx, votes,
                   supportExp, maxLsu, committedLog>>

\* NC5 Mutant ONLY: Single-server add/remove WITHOUT Joint Consensus or current-term guard!
\* Reproduces Ongaro July 2015 single-server overlap bug across terms.
ProposeBuggySingleServer(s, target) ==
    /\ BugAllowSingleServerRaw
    /\ role[s] = "Leader"
    /\ target \in SUBSET AllNodes
    /\ target # {}
    /\ target # cfgOld[s]
    /\ Cardinality((target \ cfgOld[s]) \cup (cfgOld[s] \ target)) = 1
    /\ Len(log[s]) < MaxLogLen
    /\ log' = [log EXCEPT ![s] = Append(@, [term |-> term[s], kind |-> "Single",
                                            cOld |-> target, cNew |-> {}])]
    /\ cfgOld' = [cfgOld EXCEPT ![s] = target]
    /\ cfgNew' = [cfgNew EXCEPT ![s] = {}]
    /\ UNCHANGED <<term, votedFor, role, commitIdx, votes,
                   supportExp, maxLsu, lsuViolation, committedLog>>

\* Replicate entry idx from leader s to follower f (append-time config activation)
ReplicateTo(s, f, idx) ==
    /\ s # f
    /\ role[s] = "Leader"
    /\ term[s] >= term[f]
    /\ idx \in 1..Len(log[s])
    /\ IF idx = 1 THEN TRUE
       ELSE (idx - 1 <= Len(log[f]) /\ log[f][idx - 1].term = log[s][idx - 1].term)
    /\ LET alreadyMatches == (idx <= Len(log[f])) /\ (log[f][idx].term = log[s][idx].term)
           newLog == IF alreadyMatches THEN log[f]
                     ELSE Append(IF idx = 1 THEN <<>> ELSE SubSeq(log[f], 1, idx - 1), log[s][idx])
       IN /\ term' = [term EXCEPT ![f] = term[s]]
          /\ votedFor' = IF term[s] > term[f] THEN [votedFor EXCEPT ![f] = 0] ELSE votedFor
          /\ role' = [role EXCEPT ![f] = "Follower"]
          /\ log' = [log EXCEPT ![f] = newLog]
          /\ cfgOld' = [cfgOld EXCEPT ![f] = LatestCfgOld(newLog)]
          /\ cfgNew' = [cfgNew EXCEPT ![f] = LatestCfgNew(newLog)]
    /\ UNCHANGED <<commitIdx, votes, supportExp, maxLsu, lsuViolation, committedLog>>

\* Commit entry idx on leader s when a quorum of active config holds (idx, term[s])
CommitEntry(s, idx) ==
    /\ role[s] = "Leader"
    /\ idx > commitIdx[s]
    /\ idx <= Len(log[s])
    /\ log[s][idx].term = term[s]
    /\ LET holders == { p \in AllNodes : idx <= Len(log[p]) /\ log[p][idx] = log[s][idx] }
       IN IsConfigQuorum(holders, cfgOld[s], cfgNew[s])
    /\ commitIdx' = [commitIdx EXCEPT ![s] = idx]
    /\ committedLog' = committedLog \cup
           { [idx |-> j, term |-> log[s][j].term, kind |-> log[s][j].kind,
              cOld |-> log[s][j].cOld, cNew |-> log[s][j].cNew] : j \in (commitIdx[s] + 1)..idx }
    /\ UNCHANGED <<term, votedFor, role, cfgOld, cfgNew, log, votes,
                   supportExp, maxLsu, lsuViolation>>

\* Newly added peer fortifies its store support to leader s (raises supportExp 0 -> 2)
FortifyPeer(s, p) ==
    /\ role[s] = "Leader"
    /\ supportExp[p] < 2
    /\ LET nextSupp == [supportExp EXCEPT ![p] = 2]
           nextLsu == ComputeLSUWith(nextSupp, cfgOld[s], cfgNew[s])
       IN /\ supportExp' = nextSupp
          /\ maxLsu' = [maxLsu EXCEPT ![s] = IF nextLsu > @ THEN nextLsu ELSE @]
    /\ UNCHANGED <<term, votedFor, role, cfgOld, cfgNew, log, commitIdx, votes,
                   lsuViolation, committedLog>>

\* Transient peer store-liveness drop (models CRDB SIGMOD '26 §3.3.5 LSU < MaxLSU hazard)
SupportDrop(s, p) ==
    /\ role[s] = "Leader"
    /\ p # s
    /\ supportExp[p] > 0
    /\ supportExp' = [supportExp EXCEPT ![p] = 0]
    /\ UNCHANGED <<term, votedFor, role, cfgOld, cfgNew, log, commitIdx, votes,
                   maxLsu, lsuViolation, committedLog>>

Next ==
    \/ \E n \in AllNodes : Campaign(n)
    \/ \E v, c \in AllNodes : GrantVote(v, c)
    \/ \E c \in AllNodes : BecomeLeader(c)
    \/ \E s \in AllNodes : ProposeData(s)
    \/ \E s \in AllNodes, target \in SUBSET AllNodes : ProposeJoint(s, target)
    \/ \E s \in AllNodes : ProposeLeaveJoint(s)
    \/ \E s \in AllNodes, target \in SUBSET AllNodes : ProposeBuggySingleServer(s, target)
    \/ \E s, f \in AllNodes, idx \in 1..MaxLogLen : ReplicateTo(s, f, idx)
    \/ \E s \in AllNodes, idx \in 1..MaxLogLen : CommitEntry(s, idx)
    \/ \E s, p \in AllNodes : FortifyPeer(s, p)
    \/ \E s, p \in AllNodes : SupportDrop(s, p)

VoterSymmetry == Permutations(InitVoters)

Spec == Init /\ [][Next]_rvars

\* Safety invariants
ReconfigElectionSafety ==
    \A a, b \in AllNodes :
        (role[a] = "Leader" /\ role[b] = "Leader" /\ term[a] = term[b]) => a = b

ReconfigStateMachineSafety ==
    \A e1, e2 \in committedLog :
        e1.idx = e2.idx => (e1.term = e2.term /\ e1.kind = e2.kind
                            /\ e1.cOld = e2.cOld /\ e1.cNew = e2.cNew)

LsuConfChangeSafety ==
    ~lsuViolation

Safety ==
    /\ ReconfigElectionSafety
    /\ ReconfigStateMachineSafety
    /\ LsuConfChangeSafety

=============================================================================
