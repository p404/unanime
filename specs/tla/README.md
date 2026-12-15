# `unanime` Formal Specifications & Negative Controls

Every modeled safety invariant is paired with a **reaching negative control**
proving that the check is non-vacuous and detects the exact fault class.

## 1. TLA+ Model Checking (`specs/tla/`)

| Spec / Config | Role | Expected Outcome |
|---|---|---|
| `UnanimeBase.tla` (`UnanimeBase_pos_exhaustive.cfg`) | Positive safety (all 5 invariants in `Safety`: `ElectionSafety`, `StateMachineSafety`, `LogMatching`, `CtrlNoCommittedLoss`, `LinearizableLeaseReads`) | **PASS** |
| `UnanimeReconfig.tla` (`UnanimeReconfig_pos_exhaustive.cfg`) | Positive Joint Consensus (`C_old -> C_old,new -> C_new`) + `LSU == MaxLSU` (`VoterSymmetry`) | **PASS** |
| `UnanimeBase.tla` (`UnanimeBase_nc1_unsynced_vote.cfg`) | **NC1:** `etcd#551` unsynced `VoteReq` | **VIOLATION** |
| `UnanimeBase.tla` (`UnanimeBase_nc2_truncate_corrupt.cfg`) | **NC2:** CTRL naive corrupt truncate | **VIOLATION** |
| `UnanimeBase.tla` (`UnanimeBase_nc3_lease_overlap.cfg`) | **NC3:** LeaseGuard skip commit deferral | **VIOLATION** |
| `UnanimeBase.tla` (`UnanimeBase_nc4_limbo_leak.cfg`) | **NC4:** LeaseGuard ignore limbo region | **VIOLATION** |
| `UnanimeBase.tla` (`UnanimeBase_nc6_self_count.cfg`) | **NC6:** `etcd#12257` self-count before sync | **VIOLATION** |
| `UnanimeReconfig.tla` (`UnanimeReconfig_nc5_single_server.cfg`) | **NC5:** Ongaro July 2015 single-server overlap | **VIOLATION** |
| `UnanimeReconfig.tla` (`UnanimeReconfig_nc7_lsu_guard.cfg`) | **NC7:** CRDB SIGMOD '26 `LSU < MaxLSU` conf change | **VIOLATION** |

## 2. TLA+ Trace Validation (`specs/tla-trace/UnanimeTrace.tla`)

`UnanimeTrace.tla` validates NDJSON `TraceRecord` streams emitted by
`cargo run -p unanime-sim --example export_trace` against `UnanimeBase.tla`
(positive traces satisfy `TraceAccepted = TRUE` and `Safety = TRUE`; mutated
traces violating quorum rules are rejected).

## 3. Kani CBMC Symbolic Proofs (`crates/unanime-kernel`)

| Harness | Property |
|---|---|
| `kani_disjoint_term_ownership` | Disjoint term stride & monotonicity (`base < 10_000`, `n in 1..=7`) |
| `kani_joint_quorum_intersection` | Joint Consensus `(C_old, C_new)` quorum intersection (all subsets up to 7 peers) |
| `kani_rule3_duplicate_append_preserves_suffix` | Raft Fig. 2 Rule 3 non-truncation on duplicate matching `AppendReq` |
| `kani_leaseguard_mode_b_safety` | Mode B (`LocalMonotonic`) never authorizes inherited prior-term read |
| `kani_leaseguard_mode_a_expiry_safety` | Mode A (`BoundedUncertainty`) never authorizes read past `ts.earliest + Delta` |

## 4. Lean 4 + Aeneas Extraction (`proofs/lean/`)

`proofs/lean/extracted/Out.lean` is extracted directly from `crates/unanime-kernel`
for the root items `step`, `authorize_read`, `crash_recover`, `next_owned_term`,
and `Membership::is_quorum`. `proofs/lean/Proofs.lean` proves unbounded safety
theorems directly over that extraction for:

- `next_owned_term`: disjoint term ownership and strict monotonicity across all `NodeId` pairs in `1..=7`
- `Membership::is_quorum`: joint quorum conjunction across `C_old` and `C_new`
- `authorize_read`: fail-closed fences (halted, removed, non-leader, unsynced term, empty commit, Mode B inherited-term rejection, Mode A expiry rejection)

Note: `proofs/anneal/` contains auxiliary MIR-to-Lean proof files requiring an
external `Anneal` Lean library installation, and `specs/veil/` + `specs/smt/`
contain supplementary Veil 2.0 and SMT-LIB2 (`QF_LIA`) safety models.

## 5. Proof Boundaries

- **Bounded TLC & Kani proofs** establish safety within the modeled parameter
  bounds (`Servers = {1,2,3}`, `MaxTerm`, `MaxLogLen`, `base < 10_000`); the
  Lean 4, Veil 2.0, and SMT-LIB2 models cover unbounded domains for their
  respective properties.
- **Aeneas Lean 4 extraction** targets the standalone `unanime-kernel` crate
  with zero external dependencies and `#![forbid(unsafe_code)]`.
- **Storage & OS durability boundaries:** `unanime-storage` tests exercise 6
  storage fault classes and POSIX `OsFileDevice` (`fdatasync` +
  `fsync(parent_dir)`); host durability still depends on the underlying OS and
  storage device honoring sync barriers.
