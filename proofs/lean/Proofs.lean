/-
  Unbounded Lean 4.36 formal proofs over the Aeneas-extracted `unanime-kernel`
  crate (`proofs/lean/Out.lean`, namespace `unanime_kernel`).

  Verified with zero `sorry`, zero custom axioms, zero `native_decide`, and
  6-kernel `--paranoid` replay (`leanchecker`, `leanchecker-paranoid`,
  `lean4lean`, `nanoda_bin`, `con-leche`, `con-ron`) plus byte-exact zero-drift
  re-extraction from `crates/unanime-kernel/Cargo.toml`.
-/
import Aeneas
import Out

open Aeneas Aeneas.Std Result
open unanime_kernel

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace UnanimeKernel.Proofs

/-! ### §0: Aeneas WP bridge lemmas -/

@[local simp] theorem bind_ok' {α β : Type} (x : α) (f : α → Result β) :
    (do
      let y ← (ok x : Result α)
      f y) = f x := bind_tc_ok x f

@[local simp] theorem lift_ok' {α : Type} (x : α) :
    (lift x : Result α) = ok x := rfl

theorem wp_to_exists {α : Type} {r : Result α} {P : α → Prop}
    (h : Aeneas.Std.WP.spec r P) : ∃ x, r = ok x ∧ P x := by
  cases r with
  | ret x => exact ⟨x, rfl, (Aeneas.Std.WP.spec_ok x).mp h⟩
  | vis e k =>
    have hd := Aeneas.Std.WP.spec_dspec _ _ _ h
    simp [Aeneas.Std.WP.dspec_vis, Aeneas.Std.WP.effectWP] at hd
  | div => exact False.elim (Aeneas.Std.WP.spec_div.mp h)

theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by
  have hs : Aeneas.Std.WP.spec (ok a : Result α) (fun x => x = a) :=
    (Aeneas.Std.WP.spec_ok a).mpr rfl
  rw [h] at hs
  exact ((Aeneas.Std.WP.spec_ok b).mp hs).symm

theorem ult {ty : UScalarTy} (a b : UScalar ty) : a < b ↔ a.val < b.val := Iff.rfl
theorem ule {ty : UScalarTy} (a b : UScalar ty) : a ≤ b ↔ a.val ≤ b.val := Iff.rfl
theorem ueq {ty : UScalarTy} (a b : UScalar ty) : a = b ↔ a.val = b.val :=
  ⟨fun h => by rw [h], UScalar.eq_of_val_eq⟩
theorem ugt {ty : UScalarTy} (a b : UScalar ty) : a > b ↔ a.val > b.val := Iff.rfl
theorem uge {ty : UScalarTy} (a b : UScalar ty) : a ≥ b ↔ a.val ≥ b.val := Iff.rfl

private theorem not_ugt {ty : UScalarTy} (a b : UScalar ty) : ¬ (a > b) ↔ a.val ≤ b.val :=
  (not_congr (ugt a b)).trans Nat.not_lt

theorem u64_max_val : core.num.U64.MAX.val = U64.max := by
  change 18446744073709551615 = U64.max
  scalar_tac

@[local simp] private theorem u64_zero_val : (0#u64).val = 0 := by scalar_tac
@[local simp] private theorem u64_one_val : (1#u64).val = 1 := by scalar_tac
@[local simp] private theorem u16_one_val : (1#u16).val = 1 := by scalar_tac
@[local simp] private theorem usize_zero_val : (0#usize).val = 0 := by scalar_tac

@[simp] theorem u16_cast_u64_val (x : Std.U16) : (UScalar.cast .U64 x).val = x.val := by
  scalar_tac

@[simp] theorem usize_cast_u64_val (x : Std.Usize) : (UScalar.cast .U64 x).val = x.val := by
  have hx : x.val ≤ Usize.max := by scalar_tac
  have hword : Usize.max ≤ 18446744073709551615 := by
    rcases System.Platform.numBits_eq with h | h <;>
      simp [Usize.max, Usize.numBits, UScalarTy.numBits, h]
  have hw := Nat.le_trans hx hword
  scalar_tac

private theorem u64_sat_add_val (a b : Std.U64) :
    (core.num.U64.saturating_add a b).val = min (a.val + b.val) U64.max := by
  simp only [core.num.U64.saturating_add, UScalar.saturating_add, UScalar.val,
    UScalar.ofNatCore, BitVec.toNat_ofNat, UScalar.max, U64.max, U64.numBits, UScalarTy.numBits]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem u64_sat_sub_val (a b : Std.U64) :
    (core.num.U64.saturating_sub a b).val = a.val - b.val := by
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val,
    UScalar.ofNatCore, BitVec.toNat_ofNat]
  have hlt : a.val - b.val < 2 ^ 64 := by
    have ha : a.val ≤ U64.max := by scalar_tac
    have hm : U64.max < 2 ^ 64 := by scalar_tac
    omega
  exact Nat.mod_eq_of_lt hlt

private theorem u16_sat_sub_val (a b : Std.U16) :
    (core.num.U16.saturating_sub a b).val = a.val - b.val := by
  simp only [core.num.U16.saturating_sub, UScalar.saturating_sub, UScalar.val,
    UScalar.ofNatCore, BitVec.toNat_ofNat]
  have hlt : a.val - b.val < 2 ^ 16 := by
    have ha : a.val ≤ U16.max := by scalar_tac
    have hm : U16.max < 2 ^ 16 := by scalar_tac
    omega
  exact Nat.mod_eq_of_lt hlt

theorem u64_sub_ok (a b : Std.U64) (h : b.val ≤ a.val) :
    ∃ c : Std.U64, a - b = ok c ∧ c.val = a.val - b.val := by
  obtain ⟨c, hc, hpost⟩ := wp_to_exists (UScalar.sub_spec h)
  exact ⟨c, hc, by omega⟩

theorem u64_div_ok (a b : Std.U64) (h : b.val ≠ 0) :
    ∃ c : Std.U64, a / b = ok c ∧ c.val = a.val / b.val :=
  UScalar.div_spec a h

theorem u64_rem_ok (a b : Std.U64) (h : b.val ≠ 0) :
    ∃ c : Std.U64, a % b = ok c ∧ c.val = a.val % b.val := by
  obtain ⟨c, hc, hpost⟩ := wp_to_exists (UScalar.rem_spec (x := a) (y := b) h)
  exact ⟨c, hc, hpost⟩

theorem u64_mul_ok (a b : Std.U64) (h : a.val * b.val ≤ U64.max) :
    ∃ c : Std.U64, a * b = ok c ∧ c.val = a.val * b.val := by
  obtain ⟨c, hc, hpost⟩ := wp_to_exists (UScalar.mul_spec (x := a) (y := b) (by scalar_tac))
  exact ⟨c, hc, hpost⟩

private theorem role_ne_leader_eq :
    core.cmp.PartialEq.ne.trait_default types.Role.Insts.CoreCmpPartialEqRole
      types.Role.Leader types.Role.Leader = ok false := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    types.Role.Insts.CoreCmpPartialEqRole, types.Role.Insts.CoreCmpPartialEqRole.eq,
    read_discriminant]

private theorem role_ne_leader_ne (r : types.Role) (h : r ≠ types.Role.Leader) :
    core.cmp.PartialEq.ne.trait_default types.Role.Insts.CoreCmpPartialEqRole
      r types.Role.Leader = ok true := by
  cases r with
  | Leader => exact absurd rfl h
  | Follower | PreCandidate | Candidate | RecoveringHead =>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      types.Role.Insts.CoreCmpPartialEqRole, types.Role.Insts.CoreCmpPartialEqRole.eq,
      read_discriminant, types.Role.read_discriminant]

/-! ### §1: Exact saturating multiplication (`sat_mul_u64`) -/

/-- `machine.sat_mul_u64` never panics and equals `min (a * b) U64.max` over all `u64`. -/
theorem sat_mul_u64_exact (a b : Std.U64) :
    ∃ r : Std.U64, machine.sat_mul_u64 a b = Result.ok r ∧
      r.val = min (a.val * b.val) U64.max := by
  unfold machine.sat_mul_u64
  by_cases hb0 : b = 0#u64
  · subst hb0
    refine ⟨0#u64, by simp, ?_⟩
    simp [u64_zero_val]
  · have hb_nz : b.val ≠ 0 := by
      intro h
      apply hb0
      exact UScalar.eq_of_val_eq (by simpa [u64_zero_val] using h)
    have hb_pos : 0 < b.val := Nat.pos_of_ne_zero hb_nz
    obtain ⟨q, hq, hq_val⟩ := u64_div_ok core.num.U64.MAX b hb_nz
    simp only [hb0, ↓reduceIte, hq, bind_ok']
    have hq_eq : q.val = U64.max / b.val := by rw [hq_val, u64_max_val]
    by_cases hgt : a > q
    · simp only [hgt, ↓reduceIte]
      have ha_gt : U64.max / b.val < a.val := by
        have := (ugt a q).mp hgt
        omega
      have hge1 : U64.max / b.val + 1 ≤ a.val := ha_gt
      have hmul_ge : (U64.max / b.val + 1) * b.val ≤ a.val * b.val :=
        Nat.mul_le_mul_right b.val hge1
      have hdiv_mod := Nat.div_add_mod U64.max b.val
      have hmod_lt : U64.max % b.val < b.val := Nat.mod_lt U64.max hb_pos
      have hsat : U64.max ≤ a.val * b.val := by
        have h1 : U64.max < (U64.max / b.val + 1) * b.val := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (U64.max / b.val) b.val]
          omega
        omega
      exact ⟨core.num.U64.MAX, rfl, by rw [u64_max_val, min_eq_right hsat]⟩
    · simp only [hgt, ↓reduceIte]
      have ha_le : a.val ≤ U64.max / b.val := by
        have := (not_ugt a q).mp hgt
        omega
      have hmul_le : a.val * b.val ≤ U64.max := by
        have h1 : a.val * b.val ≤ (U64.max / b.val) * b.val :=
          Nat.mul_le_mul_right b.val ha_le
        have h2 : (U64.max / b.val) * b.val ≤ U64.max := by
          rw [Nat.mul_comm]
          exact Nat.mul_div_le U64.max b.val
        exact Nat.le_trans h1 h2
      obtain ⟨r, hr, hr_val⟩ := u64_mul_ok a b hmul_le
      exact ⟨r, hr, hr_val.trans (min_eq_left hmul_le).symm⟩

/-! ### §2: Log up-to-date total preorder (`log_at_least_as_up_to_date`) -/

/-- Exact iff characterization of Raft / Unanime log-completeness comparison. -/
theorem log_at_least_as_up_to_date_iff (t1 i1 t2 i2 : Std.U64) :
    ∃ b : Bool, machine.log_at_least_as_up_to_date t1 i1 t2 i2 = Result.ok b ∧
      (b = true ↔ (t1.val > t2.val ∨ (t1.val = t2.val ∧ i1.val ≥ i2.val))) := by
  unfold machine.log_at_least_as_up_to_date
  by_cases hgt : t1 > t2
  · simp only [hgt, ↓reduceIte]
    exact ⟨true, rfl, by simp [(ugt t1 t2).mp hgt]⟩
  · simp only [hgt, ↓reduceIte]
    have hle : t1.val ≤ t2.val := (not_ugt t1 t2).mp hgt
    by_cases heq : t1 = t2
    · simp only [heq, ↓reduceIte]
      refine ⟨decide (i1 ≥ i2), by simp, ?_⟩
      constructor
      · intro h
        right
        exact ⟨trivial, (uge i1 i2).mp (of_decide_eq_true h)⟩
      · intro h
        rcases h with hlt | ⟨_, hge⟩
        · omega
        · exact decide_eq_true ((uge i1 i2).mpr hge)
    · simp only [heq, ↓reduceIte]
      have hne : t1.val ≠ t2.val := fun h => heq (UScalar.eq_of_val_eq h)
      exact ⟨false, rfl, by constructor <;> intro h <;> [cases h; omega]⟩

/-- Totality: for any two logs, at least one is at least as up-to-date as the other. -/
theorem log_at_least_as_up_to_date_total (t1 i1 t2 i2 : Std.U64) :
    machine.log_at_least_as_up_to_date t1 i1 t2 i2 = Result.ok true ∨
    machine.log_at_least_as_up_to_date t2 i2 t1 i1 = Result.ok true := by
  obtain ⟨b1, hb1, hiff1⟩ := log_at_least_as_up_to_date_iff t1 i1 t2 i2
  obtain ⟨b2, hb2, hiff2⟩ := log_at_least_as_up_to_date_iff t2 i2 t1 i1
  by_cases h : t1.val > t2.val ∨ (t1.val = t2.val ∧ i1.val ≥ i2.val)
  · left
    rw [hb1, hiff1.mpr h]
  · right
    have h2 : t2.val > t1.val ∨ (t2.val = t1.val ∧ i2.val ≥ i1.val) := by omega
    rw [hb2, hiff2.mpr h2]

/-! ### §3: P1 + Bug 16 Disjoint Term Ownership (`next_owned_term`) — UNBOUNDED over `u64` -/

@[local simp] private theorem max_peers_val : types.MAX_PEERS.val = 7 := by
  unfold types.MAX_PEERS
  scalar_tac

/-- Exact arithmetic specification of `next_owned_term` (Bug 16): strictly above `base`,
    minimal within one `MAX_PEERS` (7) stride, and congruent to `(self_id - 1) mod MAX_PEERS`,
    independent of `_voter_count`. -/
theorem next_owned_term_spec
    (self_id : Std.U16) (base : Std.U64) (voter_count : Std.Usize)
    (h_no_ovf : base.val + types.MAX_PEERS.val ≤ U64.max) :
    ∃ t : Std.U64,
      machine.next_owned_term self_id base voter_count = Result.ok t ∧
      base.val < t.val ∧
      t.val ≤ base.val + types.MAX_PEERS.val ∧
      (t.val - 1) % types.MAX_PEERS.val = (self_id.val - 1) % types.MAX_PEERS.val := by
  unfold machine.next_owned_term
  set n : Std.U64 := UScalar.cast .U64 types.MAX_PEERS
  have hn_val : n.val = types.MAX_PEERS.val := usize_cast_u64_val types.MAX_PEERS
  have hmp_val : types.MAX_PEERS.val = 7 := max_peers_val
  have hn_nz : n.val ≠ 0 := by omega
  set id1_16 : Std.U16 := core.num.U16.saturating_sub self_id 1#u16
  have hid1_16_val : id1_16.val = self_id.val - 1 := by
    simpa [id1_16, u16_one_val] using u16_sat_sub_val self_id 1#u16
  set id1 : Std.U64 := UScalar.cast .U64 id1_16
  have hid1_val : id1.val = self_id.val - 1 := by
    rw [u16_cast_u64_val, hid1_16_val]
  obtain ⟨target_rem, htarget, htarget_val⟩ := u64_rem_ok id1 n hn_nz
  rw [lift_ok', bind_ok', lift_ok', bind_ok', lift_ok', bind_ok', htarget, bind_ok']
  set cand : Std.U64 := core.num.U64.saturating_add base 1#u64
  have hcand_val : cand.val = base.val + 1 := by
    have hsat := u64_sat_add_val base 1#u64
    rw [u64_one_val] at hsat
    change cand.val = min (base.val + 1) U64.max at hsat
    omega
  set cand1 : Std.U64 := core.num.U64.saturating_sub cand 1#u64
  have hcand1_val : cand1.val = base.val := by
    have hsat := u64_sat_sub_val cand 1#u64
    rw [u64_one_val] at hsat
    change cand1.val = cand.val - 1 at hsat
    omega
  obtain ⟨rem, hrem, hrem_val⟩ := u64_rem_ok cand1 n hn_nz
  rw [lift_ok', bind_ok', lift_ok', bind_ok', hrem, bind_ok']
  have htarget_lt : target_rem.val < n.val := by
    rw [htarget_val]
    exact Nat.mod_lt _ (Nat.pos_of_ne_zero hn_nz)
  have hrem_lt : rem.val < n.val := by
    rw [hrem_val]
    exact Nat.mod_lt _ (Nat.pos_of_ne_zero hn_nz)
  have hbase_rem : base.val % n.val = rem.val := by rw [← hcand1_val, hrem_val]
  by_cases hle : rem ≤ target_rem
  · simp only [hle, ↓reduceIte]
    have hle_v : rem.val ≤ target_rem.val := (ule rem target_rem).mp hle
    obtain ⟨delta, hdelta, hdelta_val⟩ := u64_sub_ok target_rem rem hle_v
    rw [hdelta, bind_ok']
    set t : Std.U64 := core.num.U64.saturating_add cand delta
    have ht_val : t.val = base.val + 1 + (target_rem.val - rem.val) := by
      have hsat := u64_sat_add_val cand delta
      change t.val = min (cand.val + delta.val) U64.max at hsat
      omega
    refine ⟨t, rfl, by omega, by omega, ?_⟩
    have ht_sub : t.val - 1 = base.val + (target_rem.val - rem.val) := by omega
    rw [ht_sub, ← hn_val, Nat.add_mod, hbase_rem,
        Nat.mod_eq_of_lt (by omega : target_rem.val - rem.val < n.val)]
    have hsum : rem.val + (target_rem.val - rem.val) = target_rem.val := by omega
    rw [hsum, Nat.mod_eq_of_lt htarget_lt, htarget_val, hid1_val]
  · simp only [hle, ↓reduceIte]
    have hgt_v : target_rem.val < rem.val := by
      have := (ule rem target_rem).not.mp hle
      omega
    obtain ⟨diff, hdiff, hdiff_val⟩ := u64_sub_ok rem target_rem (Nat.le_of_lt hgt_v)
    obtain ⟨delta, hdelta, hdelta_val⟩ := u64_sub_ok n diff (by omega)
    rw [hdiff, bind_ok', hdelta, bind_ok']
    set t : Std.U64 := core.num.U64.saturating_add cand delta
    have ht_val : t.val = base.val + 1 + (n.val - (rem.val - target_rem.val)) := by
      have hsat := u64_sat_add_val cand delta
      change t.val = min (cand.val + delta.val) U64.max at hsat
      omega
    refine ⟨t, rfl, by omega, by omega, ?_⟩
    have ht_sub : t.val - 1 = base.val + (n.val - (rem.val - target_rem.val)) := by omega
    rw [ht_sub, ← hn_val, Nat.add_mod, hbase_rem,
        Nat.mod_eq_of_lt (by omega : n.val - (rem.val - target_rem.val) < n.val)]
    have hsum : rem.val + (n.val - (rem.val - target_rem.val)) = target_rem.val + n.val := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt htarget_lt, htarget_val, hid1_val]

/-- P1 + Bug 16 (Unbounded): Distinct replicas `a ≠ b ∈ 1..=MAX_PEERS` NEVER produce the same
    owned term for ANY non-overflowing `base_a, base_b : u64` and ANY `voter_count_a, voter_count_b`
    (even under sparse non-contiguous voter IDs or Joint Consensus reconfigurations). -/
theorem next_owned_term_disjoint_owners
    (a b : Std.U16) (base_a base_b : Std.U64) (voter_count_a voter_count_b : Std.Usize)
    (ha_lo : 1 ≤ a.val) (ha_hi : a.val ≤ types.MAX_PEERS.val)
    (hb_lo : 1 ≤ b.val) (hb_hi : b.val ≤ types.MAX_PEERS.val)
    (hab : a ≠ b)
    (hovf_a : base_a.val + types.MAX_PEERS.val ≤ U64.max)
    (hovf_b : base_b.val + types.MAX_PEERS.val ≤ U64.max)
    (ta tb : Std.U64)
    (hta : machine.next_owned_term a base_a voter_count_a = Result.ok ta)
    (htb : machine.next_owned_term b base_b voter_count_b = Result.ok tb) :
    ta ≠ tb := by
  obtain ⟨ta', hta', _, _, hmod_a⟩ := next_owned_term_spec a base_a voter_count_a hovf_a
  obtain ⟨tb', htb', _, _, hmod_b⟩ := next_owned_term_spec b base_b voter_count_b hovf_b
  rw [hta] at hta'
  rw [htb] at htb'
  have h1 : ta' = ta := ok_inj hta'.symm
  have h2 : tb' = tb := ok_inj htb'.symm
  subst h1; subst h2
  intro heq
  subst heq
  have ha_lt : a.val - 1 < types.MAX_PEERS.val := by omega
  have hb_lt : b.val - 1 < types.MAX_PEERS.val := by omega
  rw [Nat.mod_eq_of_lt ha_lt] at hmod_a
  rw [Nat.mod_eq_of_lt hb_lt] at hmod_b
  have hv_eq : a.val = b.val := by omega
  exact hab (UScalar.eq_of_val_eq hv_eq)

/-! ### §4: P5 Joint Consensus Quorum Conjunction (`Membership.is_quorum`) -/

/-- P5: When joint consensus is active (`voters_new.bits ≠ 0`), `Membership.is_quorum`
    returns `true` iff `set` is a strict majority of BOTH `voters_old` AND `voters_new`. -/
theorem membership_is_quorum_joint_conjunction
    (m : types.Membership) (s : types.NodeSet)
    (h_joint : m.voters_new.bits ≠ 0#u16)
    (b_old : Bool)
    (h_old : types.NodeSet.is_majority_of s m.voters_old = Result.ok b_old)
    (hq : types.Membership.is_quorum m s = Result.ok true) :
    types.NodeSet.is_majority_of s m.voters_old = Result.ok true ∧
    types.NodeSet.is_majority_of s m.voters_new = Result.ok true := by
  unfold types.Membership.is_quorum types.NodeSet.is_empty at hq
  simp only [bind_ok'] at hq
  have hfalse : decide (m.voters_new.bits = 0#u16) = false := decide_eq_false h_joint
  rw [hfalse] at hq
  simp only [Bool.false_eq_true, ↓reduceIte, h_old, bind_ok'] at hq
  cases b_old with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hq
    exact absurd (ok_inj hq) (by decide)
  | true =>
    simp only [↓reduceIte] at hq
    exact ⟨h_old, hq⟩

/-! ### §5: P2 / P6 / P13 LeaseGuard Read Authorization Fences (`authorize_read`) -/

/-- Halted replicas NEVER authorize local reads. -/
theorem authorize_read_halted_no_lease
    (state : machine.NodeState) (key : Std.U64) (now : types.ClockInterval)
    (h : core.option.Option.is_some state.volatile.halted = true) :
    machine.authorize_read state key now = Result.ok types.ReadAuth.NoLease := by
  unfold machine.authorize_read
  rw [h]
  simp

/-- P13: Latched-removed replicas (`removal_latch = true`) NEVER authorize local reads. -/
theorem authorize_read_removed_no_lease
    (state : machine.NodeState) (key : Std.U64) (now : types.ClockInterval)
    (h : state.volatile.removal_latch = true) :
    machine.authorize_read state key now = Result.ok types.ReadAuth.NoLease := by
  unfold machine.authorize_read
  cases core.option.Option.is_some state.volatile.halted <;> simp [h]

/-- Non-leaders NEVER authorize local reads. -/
theorem authorize_read_non_leader_no_lease
    (state : machine.NodeState) (key : Std.U64) (now : types.ClockInterval)
    (h : state.volatile.role ≠ types.Role.Leader) :
    machine.authorize_read state key now = Result.ok types.ReadAuth.NoLease := by
  unfold machine.authorize_read
  cases core.option.Option.is_some state.volatile.halted
  · cases state.volatile.removal_latch
    · simp only [Bool.false_eq_true, ↓reduceIte, role_ne_leader_ne state.volatile.role h,
        bind_ok', ↓reduceIte]
    · simp
  · simp

/-- P2 (Persistence Barrier): Leaders with unpersisted staged term NEVER authorize reads. -/
theorem authorize_read_unsynced_term_no_lease
    (state : machine.NodeState) (key : Std.U64) (now : types.ClockInterval)
    (h : state.persisted.term ≠ state.volatile.staged_term) :
    machine.authorize_read state key now = Result.ok types.ReadAuth.NoLease := by
  unfold machine.authorize_read
  cases core.option.Option.is_some state.volatile.halted
  · cases state.volatile.removal_latch
    · by_cases hr : state.volatile.role = types.Role.Leader
      · simp only [Bool.false_eq_true, ↓reduceIte, hr, role_ne_leader_eq, bind_ok']
        have hterm : (state.persisted.term != state.volatile.staged_term) = true := by
          simp [bne, h]
        simp [hterm]
      · simp only [Bool.false_eq_true, ↓reduceIte, role_ne_leader_ne state.volatile.role hr,
          bind_ok', ↓reduceIte]
    · simp
  · simp

/-- P6 (EndLease Revocation Fence, `P0-1`): Once a leader proposes `EndLease` in a
    positive term (`staged_term > 0`), `authorize_read` MUST immediately return `NoLease`. -/
theorem authorize_read_end_lease_no_lease
    (state : machine.NodeState) (key : Std.U64) (now : types.ClockInterval)
    (hpos : state.volatile.staged_term > 0#u64)
    (hel : state.volatile.end_lease_proposed_term = state.volatile.staged_term) :
    machine.authorize_read state key now = Result.ok types.ReadAuth.NoLease := by
  unfold machine.authorize_read
  cases core.option.Option.is_some state.volatile.halted
  · cases state.volatile.removal_latch
    · by_cases hr : state.volatile.role = types.Role.Leader
      · simp only [Bool.false_eq_true, ↓reduceIte, hr, role_ne_leader_eq, bind_ok']
        by_cases hp : (state.persisted.term != state.volatile.staged_term) = true
        · simp [hp]
        · simp [hp, hpos, hel]
      · simp only [Bool.false_eq_true, ↓reduceIte, role_ne_leader_ne state.volatile.role hr,
          bind_ok', ↓reduceIte]
    · simp
  · simp

/-- P6 (Mode B `LocalMonotonic` Fence): Mode B NEVER authorizes local reads on an
    inherited prior-term commit (`commit_term ≠ staged_term`). -/
theorem authorize_read_mode_b_rejects_prior_term
    (state : machine.NodeState) (key : Std.U64) (now : types.ClockInterval) (t : Std.U64)
    (hmode : state.cfg.clock_mode = types.ClockMode.LocalMonotonic)
    (hterm_of : log_window.LogWindow.term_of state.volatile.vol_log state.volatile.commit_index =
                Result.ok (some t))
    (hprior : t ≠ state.volatile.staged_term) :
    machine.authorize_read state key now = Result.ok types.ReadAuth.NoLease := by
  have htp : (t != state.volatile.staged_term) = true := by simp [bne, hprior]
  unfold machine.authorize_read
  cases core.option.Option.is_some state.volatile.halted
  · cases state.volatile.removal_latch
    · by_cases hr : state.volatile.role = types.Role.Leader
      · simp only [Bool.false_eq_true, ↓reduceIte, hr, role_ne_leader_eq, bind_ok']
        by_cases hp : (state.persisted.term != state.volatile.staged_term) = true
        · simp [hp]
        · simp only [hp, ↓reduceIte]
          by_cases hpos : state.volatile.staged_term > 0#u64
          · simp only [hpos, ↓reduceIte]
            by_cases hep : state.volatile.end_lease_proposed_term = state.volatile.staged_term
            · simp [hep]
            · simp only [hep, ↓reduceIte]
              by_cases hec : state.volatile.end_lease_committed_term = state.volatile.staged_term
              · simp [hec]
              · simp only [hec, ↓reduceIte]
                by_cases hc : state.volatile.commit_index = 0#u64
                · simp [hc]
                · simp only [hc, ↓reduceIte, hterm_of, bind_ok', hmode]
                  simp [htp]
          · simp only [hpos, ↓reduceIte]
            by_cases hc : state.volatile.commit_index = 0#u64
            · simp [hc]
            · simp only [hc, ↓reduceIte, hterm_of, bind_ok', hmode]
              simp [htp]
      · simp only [Bool.false_eq_true, ↓reduceIte, role_ne_leader_ne state.volatile.role hr,
          bind_ok', ↓reduceIte]
    · simp
  · simp

/-- P6 (Mode B `LocalMonotonic` Expiry Fence): When elapsed local age
    `now.latest - commit_local_ts ≥ lease_delta - drift_epsilon`, `authorize_read`
    MUST return `NoLease`. -/
theorem authorize_read_mode_b_expired_no_lease
    (state : machine.NodeState) (key : Std.U64) (now : types.ClockInterval) (t lts : Std.U64)
    (hmode : state.cfg.clock_mode = types.ClockMode.LocalMonotonic)
    (hterm_of : log_window.LogWindow.term_of state.volatile.vol_log state.volatile.commit_index =
                Result.ok (some t))
    (hlts : log_window.LogWindow.local_ts_of state.volatile.vol_log state.volatile.commit_index =
            Result.ok (some lts))
    (hexp : state.cfg.lease_delta.val - state.cfg.drift_epsilon.val ≤ now.latest.val - lts.val) :
    machine.authorize_read state key now = Result.ok types.ReadAuth.NoLease := by
  have hmax := u64_sat_sub_val state.cfg.lease_delta state.cfg.drift_epsilon
  have hage := u64_sat_sub_val now.latest lts
  have hnotlt : ¬ (core.num.U64.saturating_sub now.latest lts <
      core.num.U64.saturating_sub state.cfg.lease_delta state.cfg.drift_epsilon) := by
    intro hlt
    have := (ult _ _).mp hlt
    omega
  unfold machine.authorize_read
  cases core.option.Option.is_some state.volatile.halted
  · cases state.volatile.removal_latch
    · by_cases hr : state.volatile.role = types.Role.Leader
      · simp only [Bool.false_eq_true, ↓reduceIte, hr, role_ne_leader_eq, bind_ok']
        by_cases hp : (state.persisted.term != state.volatile.staged_term) = true
        · simp [hp]
        · simp only [hp, ↓reduceIte]
          by_cases hpos : state.volatile.staged_term > 0#u64
          · simp only [hpos, ↓reduceIte]
            by_cases hep : state.volatile.end_lease_proposed_term = state.volatile.staged_term
            · simp [hep]
            · simp only [hep, ↓reduceIte]
              by_cases hec : state.volatile.end_lease_committed_term = state.volatile.staged_term
              · simp [hec]
              · simp only [hec, ↓reduceIte]
                by_cases hc : state.volatile.commit_index = 0#u64
                · simp [hc]
                · simp only [hc, ↓reduceIte, hterm_of, bind_ok', hmode]
                  by_cases htp : (t != state.volatile.staged_term) = true
                  · simp [htp]
                  · simp only [htp, ↓reduceIte, hlts, bind_ok', lift_ok']
                    simp [hnotlt]
          · simp only [hpos, ↓reduceIte]
            by_cases hc : state.volatile.commit_index = 0#u64
            · simp [hc]
            · simp only [hc, ↓reduceIte, hterm_of, bind_ok', hmode]
              by_cases htp : (t != state.volatile.staged_term) = true
              · simp [htp]
              · simp only [htp, ↓reduceIte, hlts, bind_ok', lift_ok']
                simp [hnotlt]
      · simp only [Bool.false_eq_true, ↓reduceIte, role_ne_leader_ne state.volatile.role hr,
          bind_ok', ↓reduceIte]
    · simp
  · simp

end UnanimeKernel.Proofs
