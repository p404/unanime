module

public import Veil

/-!
# UnanimeModelCheck (Veil 2.0 Executable Model Checking + Expectation Gate)

Finite-domain Veil 2.0 model of Unanime's term-ownership, LeaseGuard exclusivity,
and RemovalLatch fencing verified via `#model_check compiled` with explicit
`-- expect: no violation` annotation.
-/

veil module UnanimeModelCheck

type node
type term

instantiate term_ord : TotalOrder term
open TotalOrder

relation term_owner : term → node → Bool
relation persisted_term : node → term → Bool
relation leader : node → term → Bool
relation lease_active : node → term → Bool
relation lease_fenced : term → Bool
relation removed : node → Bool

#gen_state

after_init {
  term_owner T N := false
  persisted_term N T := false
  leader N T := false
  lease_active N T := false
  lease_fenced T := false
  removed N := false
}

action claim_term_owner (n : node) (t : term) {
  require ∀ N, ¬ term_owner t N
  term_owner t n := true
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

action acquire_lease (n : node) (t : term) {
  require leader n t
  require persisted_term n t
  require ¬ removed n
  require ¬ lease_fenced t
  require ∀ N' T', lease_active N' T' → (N' = n ∧ T' = t)
  lease_active n t := true
}

action latch_removed (n : node) {
  removed n := true
  lease_active n T := false
}

safety [election_safety]
  leader N1 T ∧ leader N2 T → N1 = N2

safety [lease_exclusivity]
  lease_active N1 T1 ∧ lease_active N2 T2 → N1 = N2 ∧ T1 = T2

safety [removed_never_holds_lease]
  removed N → ¬ lease_active N T

safety [lease_requires_persisted_term]
  lease_active N T → persisted_term N T

termination false

#gen_spec

-- expect: no violation
#model_check compiled {
  node := Fin 2,
  term := Fin 3
}

end UnanimeModelCheck
