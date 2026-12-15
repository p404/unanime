--------------------------- MODULE UnanimeWarp ----------------------------
(*
 * UnanimeWarp.tla — GPU-friendly fixed-channel TLA+ model of
 * Unanime's PersistAck barrier, disjoint-term ownership, forward-before-leader-sync,
 * and CTRL corrupt-tail safety (zero heterogeneous message sets!).
 *)
EXTENDS Naturals, FiniteSets

CONSTANTS
    MaxTerm,
    BugUnsyncedVote,
    BugSelfCountBeforeSync

VARIABLES
    persTerm,      \* [1..3 -> 0..MaxTerm]
    persVote,      \* [1..3 -> 0..3]
    volTerm,       \* [1..3 -> 0..MaxTerm]
    volVote,       \* [1..3 -> 0..3]
    role,          \* [1..3 -> 0..2] (0=Follower, 1=Candidate, 2=Leader)
    \* Single-slot log model for massive GPU breadth across crashes/terms:
    \* persVal[s] in 0..2 (0=empty, 1=valA, 2=valB), persValTerm[s] in 0..MaxTerm
    persVal,
    persValTerm,
    volVal,
    volValTerm,
    commitVal,     \* [1..3 -> 0..2]
    \* Fixed-channel network (no heterogeneous union set -> pure GPU bit-packed state!)
    voteReqTerm,   \* [1..3 -> 0..MaxTerm]: highest VoteReq term broadcast by candidate s
    voteGrantTo,   \* [1..3 -> 0..3]: voter s granted vote to candidate in voteGrantTerm[s]
    voteGrantTerm, \* [1..3 -> 0..MaxTerm]
    appendVal,     \* [1..3 -> 0..2]: leader s forwarded value at slot 1
    appendTerm,    \* [1..3 -> 0..MaxTerm]
    ackFrom        \* [1..3 -> [1..3 -> 0..MaxTerm]]: leader l received durable ack from f in term

vars == <<persTerm, persVote, volTerm, volVote, role,
          persVal, persValTerm, volVal, volValTerm, commitVal,
          voteReqTerm, voteGrantTo, voteGrantTerm, appendVal, appendTerm, ackFrom>>

Servers == 1..3

\* Disjoint term stride: s=1 owns 1,4; s=2 owns 2,5; s=3 owns 3,6
NextOwned(s, cur) ==
    IF s > cur /\ s <= MaxTerm THEN s
    ELSE IF s + 3 > cur /\ s + 3 <= MaxTerm THEN s + 3
    ELSE 0

Init ==
    /\ persTerm = [s \in Servers |-> 0]
    /\ persVote = [s \in Servers |-> 0]
    /\ volTerm = [s \in Servers |-> 0]
    /\ volVote = [s \in Servers |-> 0]
    /\ role = [s \in Servers |-> 0]
    /\ persVal = [s \in Servers |-> 0]
    /\ persValTerm = [s \in Servers |-> 0]
    /\ volVal = [s \in Servers |-> 0]
    /\ volValTerm = [s \in Servers |-> 0]
    /\ commitVal = [s \in Servers |-> 0]
    /\ voteReqTerm = [s \in Servers |-> 0]
    /\ voteGrantTo = [s \in Servers |-> 0]
    /\ voteGrantTerm = [s \in Servers |-> 0]
    /\ appendVal = [s \in Servers |-> 0]
    /\ appendTerm = [s \in Servers |-> 0]
    /\ ackFrom = [l \in Servers |-> [f \in Servers |-> 0]]

\* 1. Candidate stages disjoint term; Rule P1 holds voteReqTerm until PersistHardState
StartElection(s) ==
    LET nt == NextOwned(s, volTerm[s])
    IN /\ nt > 0
       /\ volTerm' = [volTerm EXCEPT ![s] = nt]
       /\ volVote' = [volVote EXCEPT ![s] = s]
       /\ role' = [role EXCEPT ![s] = 1]
       /\ voteReqTerm' = IF BugUnsyncedVote THEN [voteReqTerm EXCEPT ![s] = nt] ELSE voteReqTerm
       /\ UNCHANGED <<persTerm, persVote, persVal, persValTerm, volVal, volValTerm,
                      commitVal, voteGrantTo, voteGrantTerm, appendVal, appendTerm, ackFrom>>

\* 2. Superblock HardState PersistAck releases held VoteReq
PersistHardState(s) ==
    /\ (persTerm[s] < volTerm[s]) \/ (persTerm[s] = volTerm[s] /\ persVote[s] # volVote[s])
    /\ persTerm' = [persTerm EXCEPT ![s] = volTerm[s]]
    /\ persVote' = [persVote EXCEPT ![s] = volVote[s]]
    /\ voteReqTerm' = IF role[s] = 1 THEN [voteReqTerm EXCEPT ![s] = volTerm[s]] ELSE voteReqTerm
    /\ UNCHANGED <<volTerm, volVote, role, persVal, persValTerm, volVal, volValTerm,
                   commitVal, voteGrantTo, voteGrantTerm, appendVal, appendTerm, ackFrom>>

\* 3. Voter atomically persists HardState and grants vote if candidate log >= voter log
GrantVote(v, c) ==
    /\ v # c
    /\ voteReqTerm[c] > 0
    /\ voteReqTerm[c] >= volTerm[v]
    /\ (voteReqTerm[c] > volTerm[v] \/ volVote[v] = 0 \/ volVote[v] = c)
    /\ (persValTerm[c] > persValTerm[v]
        \/ (persValTerm[c] = persValTerm[v] /\ (persVal[c] > 0 \/ persVal[v] = 0)))
    /\ persTerm' = [persTerm EXCEPT ![v] = voteReqTerm[c]]
    /\ persVote' = [persVote EXCEPT ![v] = c]
    /\ volTerm' = [volTerm EXCEPT ![v] = voteReqTerm[c]]
    /\ volVote' = [volVote EXCEPT ![v] = c]
    /\ role' = IF voteReqTerm[c] > volTerm[v] THEN [role EXCEPT ![v] = 0] ELSE role
    /\ voteGrantTo' = [voteGrantTo EXCEPT ![v] = c]
    /\ voteGrantTerm' = [voteGrantTerm EXCEPT ![v] = voteReqTerm[c]]
    /\ UNCHANGED <<persVal, persValTerm, volVal, volValTerm, commitVal,
                   voteReqTerm, appendVal, appendTerm, ackFrom>>

\* 4. Candidate becomes Leader on 2-of-3 quorum (self + 1 voter)
BecomeLeader(c, v) ==
    /\ c # v
    /\ role[c] = 1
    /\ (BugUnsyncedVote \/ persTerm[c] = volTerm[c])
    /\ voteGrantTo[v] = c
    /\ voteGrantTerm[v] = volTerm[c]
    /\ role' = [role EXCEPT ![c] = 2]
    /\ volVal' = [volVal EXCEPT ![c] = persVal[c]]
    /\ volValTerm' = [volValTerm EXCEPT ![c] = persValTerm[c]]
    /\ UNCHANGED <<persTerm, persVote, volTerm, volVote, persVal, persValTerm,
                   commitVal, voteReqTerm, voteGrantTo, voteGrantTerm,
                   appendVal, appendTerm, ackFrom>>

\* 5. Leader proposes value (forward-before-leader-sync!)
ProposeAndForward(l, val) ==
    /\ role[l] = 2
    /\ (BugUnsyncedVote \/ persTerm[l] = volTerm[l])
    /\ volVal[l] = 0
    /\ val \in 1..2
    /\ volVal' = [volVal EXCEPT ![l] = val]
    /\ volValTerm' = [volValTerm EXCEPT ![l] = volTerm[l]]
    /\ appendVal' = [appendVal EXCEPT ![l] = val]
    /\ appendTerm' = [appendTerm EXCEPT ![l] = volTerm[l]]
    /\ ackFrom' = IF BugSelfCountBeforeSync
                  THEN [ackFrom EXCEPT ![l][l] = volTerm[l]]
                  ELSE ackFrom
    /\ UNCHANGED <<persTerm, persVote, volTerm, volVote, role, persVal, persValTerm,
                   commitVal, voteReqTerm, voteGrantTo, voteGrantTerm>>

\* 6. Leader local WAL PersistAck
PersistLeaderWal(l) ==
    /\ role[l] = 2
    /\ persTerm[l] = volTerm[l]
    /\ volVal[l] > 0
    /\ persVal[l] = 0
    /\ persVal' = [persVal EXCEPT ![l] = volVal[l]]
    /\ persValTerm' = [persValTerm EXCEPT ![l] = volValTerm[l]]
    /\ ackFrom' = [ackFrom EXCEPT ![l][l] = volTerm[l]]
    /\ UNCHANGED <<persTerm, persVote, volTerm, volVote, role, volVal, volValTerm,
                   commitVal, voteReqTerm, voteGrantTo, voteGrantTerm, appendVal, appendTerm>>

\* 7. Follower receives forwarded AppendReq, persists WAL durably, acks leader
FollowerPersistAppend(f, l) ==
    /\ f # l
    /\ appendVal[l] > 0
    /\ appendTerm[l] >= volTerm[f]
    /\ persTerm' = [persTerm EXCEPT ![f] = appendTerm[l]]
    /\ persVote' = IF appendTerm[l] > volTerm[f] THEN [persVote EXCEPT ![f] = 0] ELSE persVote
    /\ volTerm' = [volTerm EXCEPT ![f] = appendTerm[l]]
    /\ volVote' = IF appendTerm[l] > volTerm[f] THEN [volVote EXCEPT ![f] = 0] ELSE volVote
    /\ role' = [role EXCEPT ![f] = 0]
    /\ persVal' = [persVal EXCEPT ![f] = appendVal[l]]
    /\ persValTerm' = [persValTerm EXCEPT ![f] = appendTerm[l]]
    /\ volVal' = [volVal EXCEPT ![f] = appendVal[l]]
    /\ volValTerm' = [volValTerm EXCEPT ![f] = appendTerm[l]]
    /\ ackFrom' = [ackFrom EXCEPT ![l][f] = appendTerm[l]]
    /\ UNCHANGED <<commitVal, voteReqTerm, voteGrantTo, voteGrantTerm, appendVal, appendTerm>>

\* 8. Leader commits once 2-of-3 replicas have durably persisted slot 1 in volTerm[l]
CommitSlot(l) ==
    /\ role[l] = 2
    /\ volVal[l] > 0
    /\ volValTerm[l] = volTerm[l]
    /\ commitVal[l] = 0
    /\ Cardinality({ p \in Servers : ackFrom[l][p] = volTerm[l] }) >= 2
    /\ commitVal' = [commitVal EXCEPT ![l] = volVal[l]]
    /\ UNCHANGED <<persTerm, persVote, volTerm, volVote, role, persVal, persValTerm,
                   volVal, volValTerm, voteReqTerm, voteGrantTo, voteGrantTerm,
                   appendVal, appendTerm, ackFrom>>

\* 9. Crash & restart replica from durable pers* state
Crash(s) ==
    /\ volTerm' = [volTerm EXCEPT ![s] = persTerm[s]]
    /\ volVote' = [volVote EXCEPT ![s] = persVote[s]]
    /\ volVal' = [volVal EXCEPT ![s] = persVal[s]]
    /\ volValTerm' = [volValTerm EXCEPT ![s] = persValTerm[s]]
    /\ role' = [role EXCEPT ![s] = 0]
    /\ UNCHANGED <<persTerm, persVote, persVal, persValTerm, commitVal,
                   voteReqTerm, voteGrantTo, voteGrantTerm, appendVal, appendTerm, ackFrom>>

Next ==
    \/ \E s \in Servers : StartElection(s)
    \/ \E s \in Servers : PersistHardState(s)
    \/ \E v, c \in Servers : GrantVote(v, c)
    \/ \E c, v \in Servers : BecomeLeader(c, v)
    \/ \E l \in Servers, val \in 1..2 : ProposeAndForward(l, val)
    \/ \E l \in Servers : PersistLeaderWal(l)
    \/ \E f, l \in Servers : FollowerPersistAppend(f, l)
    \/ \E l \in Servers : CommitSlot(l)
    \/ \E s \in Servers : Crash(s)

Spec == Init /\ [][Next]_vars

ElectionSafety ==
    \A a, b \in Servers :
        (role[a] = 2 /\ role[b] = 2 /\ volTerm[a] = volTerm[b]) => a = b

StateMachineSafety ==
    \A a, b \in Servers :
        (commitVal[a] > 0 /\ commitVal[b] > 0) => commitVal[a] = commitVal[b]

Safety == ElectionSafety /\ StateMachineSafety

=============================================================================
