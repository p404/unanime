--------------------------- MODULE UnanimeTrace ----------------------------
(*
 * UnanimeTrace.tla — Trace Validation over `UnanimeBase`.
 *
 * Consumes totally-ordered O(1) NDJSON `TraceRecord` streams emitted by
 * `unanime-sim` runs (path configured via `IOEnv.JSON` or `TRACE_PATH`).
 *)
EXTENDS UnanimeBase, Json, IOUtils, TLC

TracePath ==
    IF "JSON" \in DOMAIN IOEnv THEN IOEnv.JSON
    ELSE IF "TRACE_PATH" \in DOMAIN IOEnv THEN IOEnv.TRACE_PATH
    ELSE "trace.ndjson"

TraceLog == ndJsonDeserialize(TracePath)

TraceView == <<vars, TLCGet("level")>>

CurLine == TLCGet("level")

MatchScalarPostStateNext(s, rec) ==
    /\ persTerm'[s] = rec.pers_term
    /\ volTerm'[s] = rec.vol_term
    /\ role'[s] = rec.role
    /\ Len(persLog'[s]) = rec.pers_log_len
    /\ Len(volLog'[s]) = rec.vol_log_len
    /\ commitIndex'[s] = rec.commit_index

TraceNext ==
    /\ CurLine <= Len(TraceLog)
    /\ LET rec == TraceLog[CurLine]
           s == rec.node
       IN /\ CASE rec.action = "StartElection"      -> StartElection(s)
               [] rec.action = "PersistHardState"   -> PersistHardState(s)
               [] rec.action = "HandleVoteReq"      -> \E m \in messages : HandleVoteReq(s, m)
               [] rec.action = "HandleVoteResp"     -> \E m \in messages : HandleVoteResp(s, m)
               [] rec.action = "ProposeAndForward"  -> ProposeAndForward(s, rec.arg1, rec.arg2)
               [] rec.action = "ReplicateExisting"  -> ReplicateExisting(s, rec.arg1)
               [] rec.action = "PersistLeaderWal"   -> PersistLeaderWal(s)
               [] rec.action = "HandleAppendReq"    -> \E m \in messages : HandleAppendReq(s, m)
               [] rec.action = "HandleAppendResp"   -> \E m \in messages : HandleAppendResp(s, m)
               [] rec.action = "AdvanceCommitIndex" -> AdvanceCommitIndex(s, rec.arg1)
               [] rec.action = "LeaseGuardRead"     -> LeaseGuardRead(s, rec.arg1)
               [] rec.action = "CrashAndRestart"    -> CrashAndRestart(s)
               [] rec.action = "CorruptDiskSlot"    -> CorruptDiskSlot(s, rec.arg1)
               [] rec.action = "CtrlRepairFromPeer" -> CtrlRepairFromPeer(s, rec.arg1, rec.arg2)
               [] rec.action = "TickClock"          -> TickClock
               [] OTHER -> FALSE
          /\ (rec.action = "TickClock" \/ MatchScalarPostStateNext(s, rec))

TraceSpec == Init /\ [][TraceNext]_vars

TraceAccepted ==
    TLCGet("stats").diameter - 1 = Len(TraceLog)

=============================================================================
