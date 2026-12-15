module

public import Veil

/-!
# UnanimeProtocol (Veil 2.0 EPR Inductive Safety Specification)

Unbounded Effectively Propositional (EPR) inductive safety model of Unanime's
core consensus and fencing mechanisms, checked with cvc5 proof reconstruction
inside the Lean 4.35 kernel (`smt_trusted: false`) and 6-kernel `--paranoid`
replay:

1. **Disjoint term ownership (`P1`)**: each term is owned by at most one voter;
   at most one leader can be elected per term, and voters cast at most one vote
   per term.
2. **Leader completeness & commit agreement (`P1`/`P3`)**: an abstract leader
   proposes at most one value per `(slot, term)` and respects any prior-term
   committed value, preserving cross-term commit agreement (`commit_agreement`).
   *(Abstract protocol-level model; quorum-intersection derivation is proved
   separately in TLA+, Kani, Z3/cvc5, and Lean 4.)*
3. **LeaseGuard exclusivity (`P6`)**: at most one replica holds an active read
   lease globally across all terms; acquiring a lease in term `t` requires prior
   leases to be fenced/expired (`lease_fenced`).
4. **RemovalLatch fencing (`P13`)**: once a replica latches removal, its lease
   is revoked and it can never re-acquire leadership or a read lease.
5. **Persistence barrier (`P2`)**: a leader can only activate a read lease once
   its current term is durably persisted (`persisted_term`).
-/

veil module UnanimeProtocol

type node
type term
type slot
type val

instantiate term_ord : TotalOrder term
open TotalOrder

-- Plain-function relation carrier for compact 6-kernel paranoid export.
veil_set_field_representation relation Veil.CanonicalField

-- Disjoint term ownership: each term has at most one owner.
relation term_owner : term → node → Bool

-- Durable vote and persisted term per node.
relation voted : node → term → node → Bool
relation persisted_term : node → term → Bool

-- Active leader and LeaseGuard state.
relation leader : node → term → Bool
relation lease_active : node → term → Bool
relation lease_fenced : term → Bool

-- Monotonic RemovalLatch.
relation removed : node → Bool

-- Proposals and committed values.
relation proposed : slot → term → val → Bool
relation committed : slot → term → val → Bool

#gen_state

after_init {
  term_owner T N := false
  voted N T C := false
  persisted_term N T := false
  leader N T := false
  lease_active N T := false
  lease_fenced T := false
  removed N := false
  proposed S T V := false
  committed S T V := false
}

-- Register unique owner for a fresh term (disjoint term-space allocation).
action claim_term_owner (n : node) (t : term) {
  require ∀ N, ¬ term_owner t N
  term_owner t n := true
}

-- Voter casts durable vote for the term's owner (at most once per term).
action cast_vote (v : node) (t : term) (c : node) {
  require ¬ removed v
  require term_owner t c
  require ∀ C, ¬ voted v t C
  voted v t c := true
  persisted_term v t := true
}

-- Persist current term durably on a replica.
action persist_term (n : node) (t : term) {
  persisted_term n t := true
}

-- Elect the term owner as leader for `t` (strictly higher than prior leaders).
action elect_leader (n : node) (t : term) {
  require ¬ removed n
  require term_owner t n
  require ∀ N T, leader N T → le T t ∧ T ≠ t
  leader n t := true
}

-- Prior lease expires or EndLease commits, fencing term `t`.
action fence_lease (t : term) {
  lease_fenced t := true
  lease_active N t := false
}

-- Leader activates LeaseGuard at term `t` ONLY if:
--   (a) it is leader at `t`,
--   (b) its term `t` is durably persisted (`P9`),
--   (c) it is not removed (`P8`),
--   (d) its own term is not already fenced, and
--   (e) every other active lease term is already fenced (`P4`).
action acquire_lease (n : node) (t : term) {
  require leader n t
  require persisted_term n t
  require ¬ removed n
  require ¬ lease_fenced t
  require ∀ N' T', lease_active N' T' → (N' = n ∧ T' = t)
  lease_active n t := true
}

-- RemovalLatch triggers when a node observes itself outside membership (`P8`).
action latch_removed (n : node) {
  removed n := true
  lease_active n T := false
}

-- Leader proposes a value for `slot` at term `t`, obeying Leader Completeness.
action propose_val (n : node) (s : slot) (t : term) (v : val) {
  require leader n t
  require ∀ V, ¬ proposed s t V
  require ∀ T' V', committed s T' V' → V' = v
  proposed s t v := true
}

-- Quorum commits a proposed `(slot, term, val)`.
action commit_val (s : slot) (t : term) (v : val) {
  require proposed s t v
  require ∀ T' V', committed s T' V' → V' = v
  committed s t v := true
}

-- Core safety properties (`P1`, `P2`, `P4`, `P8`, `P9`)
safety [election_safety]
  leader N1 T ∧ leader N2 T → N1 = N2

safety [unique_vote_per_term]
  voted N T C1 ∧ voted N T C2 → C1 = C2

safety [commit_agreement]
  committed S T1 V1 ∧ committed S T2 V2 → V1 = V2

safety [lease_exclusivity]
  lease_active N1 T1 ∧ lease_active N2 T2 → N1 = N2 ∧ T1 = T2

safety [removed_never_holds_lease]
  removed N → ¬ lease_active N T

safety [lease_requires_persisted_term]
  lease_active N T → persisted_term N T

-- Supporting inductive invariants (pure EPR)
invariant [unique_term_owner]
  term_owner T N1 ∧ term_owner T N2 → N1 = N2

invariant [leader_is_term_owner]
  leader N T → term_owner T N

invariant [lease_implies_leader]
  lease_active N T → leader N T

invariant [lease_not_fenced]
  lease_active N T → ¬ lease_fenced T

invariant [proposed_unique_per_term]
  proposed S T V1 ∧ proposed S T V2 → V1 = V2

invariant [committed_implies_proposed]
  committed S T V → proposed S T V

#gen_spec
#check_invariants

end UnanimeProtocol
