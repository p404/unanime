module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

def u64Val (n : Nat) : Val :=
  .scalar ⟨.i64, false, BitVec.ofNat 128 n⟩

def boolRet (b : Bool) : TerminalOut :=
  .returned ⟨.bool b, ⟨[]⟩⟩

/-- Concrete behavioral witnesses for `log_at_least_as_up_to_date(t1, i1, t2, i2)`
    paired with universal `BodyVerified` (all `2^256` `u64^4` inputs UB-free and
    panic-free via `AutoProve.bodyVerified_of_autoVerifyAcyclic`). -/
noncomputable def logUpToDateSpec (program : Program) : Prop :=
  let entry := entryProgForBody program 0
  let qHigherTerm : Query := { args := [u64Val 5, u64Val 1, u64Val 4, u64Val 99] }
  let qLowerTerm  : Query := { args := [u64Val 4, u64Val 99, u64Val 5, u64Val 1] }
  let qEqTermGe   : Query := { args := [u64Val 4, u64Val 10, u64Val 4, u64Val 10] }
  let qEqTermLt   : Query := { args := [u64Val 4, u64Val 9, u64Val 4, u64Val 10] }
  (SatisfiesPost entry qHigherTerm (fun o => o = boolRet true) ∧
    ¬ Diverges entry qHigherTerm ∧ Behavior entry qHigherTerm (boolRet true)) ∧
  (SatisfiesPost entry qLowerTerm (fun o => o = boolRet false) ∧
    ¬ Diverges entry qLowerTerm ∧ Behavior entry qLowerTerm (boolRet false)) ∧
  (SatisfiesPost entry qEqTermGe (fun o => o = boolRet true) ∧
    ¬ Diverges entry qEqTermGe ∧ Behavior entry qEqTermGe (boolRet true)) ∧
  (SatisfiesPost entry qEqTermLt (fun o => o = boolRet false) ∧
    ¬ Diverges entry qEqTermLt ∧ Behavior entry qEqTermLt (boolRet false))

noncomputable def specs : Specs := ⟨fun _ _ => True, logUpToDateSpec⟩

end Spec

end
