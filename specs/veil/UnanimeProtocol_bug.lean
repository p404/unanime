module

public import Veil

/-!
# UnanimeProtocol_bug (Negative Control: Missing Lease Fencing)

Exact copy of `UnanimeProtocol.lean` omitting the cross-term lease fencing guard
(`∀ N' T', lease_active N' T' → (N' = n ∧ T' = t)`) in `acquire_lease`.
Without fencing the prior leader's lease before activating a new term's lease,
two distinct leaders at `T1 < T2` can simultaneously hold active leases,
falsifying `lease_exclusivity` (`P4`).

Expected verifier outcome: `violation` (`--expect violation`).
-/

veil module UnanimeProtocol_bug

type node
type term
type slot
type val

instantiate term_ord : TotalOrder term
open TotalOrder

veil_set_field_representation relation Veil.CanonicalField

relation term_owner : term → node → Bool
relation voted : node → term → node → Bool
relation persisted_term : node → term → Bool
relation leader : node → term → Bool
relation lease_active : node → term → Bool
relation lease_fenced : term → Bool
relation removed : node → Bool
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

action claim_term_owner (n : node) (t : term) {
  require ∀ N, ¬ term_owner t N
  term_owner t n := true
}

action cast_vote (v : node) (t : term) (c : node) {
  require ¬ removed v
  require term_owner t c
  require ∀ C, ¬ voted v t C
  voted v t c := true
  persisted_term v t := true
}

action persist_term (n : node) (t : term) {
  persisted_term n t := true
}

action elect_leader (n : node) (t : term) {
  require ¬ removed n
  require term_owner t n
  require ∀ N T, leader N T → le T t ∧ T ≠ t
  leader n t := true
}

action fence_lease (t : term) {
  lease_fenced t := true
  lease_active N t := false
}

-- BUG: omits fencing prior active leases before activating a new lease!
action acquire_lease (n : node) (t : term) {
  require leader n t
  require persisted_term n t
  require ¬ removed n
  require ¬ lease_fenced t
  lease_active n t := true
}

action latch_removed (n : node) {
  removed n := true
  lease_active n T := false
}

action propose_val (n : node) (s : slot) (t : term) (v : val) {
  require leader n t
  require ∀ V, ¬ proposed s t V
  require ∀ T' V', committed s T' V' → V' = v
  proposed s t v := true
}

action commit_val (s : slot) (t : term) (v : val) {
  require proposed s t v
  require ∀ T' V', committed s T' V' → V' = v
  committed s t v := true
}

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

end UnanimeProtocol_bug
