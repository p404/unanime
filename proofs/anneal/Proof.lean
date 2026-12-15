module
prelude
public import Expected
import Anneal.MirWp
import Anneal.AiPcc

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp
open Anneal.AiPcc

private theorem execHigherTerm :
    execProg (entryProgForBody Captured.program 0) 64
      { args := [Spec.u64Val 5, Spec.u64Val 1, Spec.u64Val 4, Spec.u64Val 99] }
      (fun o => o = Spec.boolRet true) := rfl

private theorem execLowerTerm :
    execProg (entryProgForBody Captured.program 0) 64
      { args := [Spec.u64Val 4, Spec.u64Val 99, Spec.u64Val 5, Spec.u64Val 1] }
      (fun o => o = Spec.boolRet false) := rfl

private theorem execEqTermGe :
    execProg (entryProgForBody Captured.program 0) 64
      { args := [Spec.u64Val 4, Spec.u64Val 10, Spec.u64Val 4, Spec.u64Val 10] }
      (fun o => o = Spec.boolRet true) := rfl

private theorem execEqTermLt :
    execProg (entryProgForBody Captured.program 0) 64
      { args := [Spec.u64Val 4, Spec.u64Val 9, Spec.u64Val 4, Spec.u64Val 10] }
      (fun o => o = Spec.boolRet false) := rfl

private theorem totalCorrectness : Spec.logUpToDateSpec Captured.program := by
  have ⟨p1, t1, _, r1, e1⟩ :=
    wellFormed_and_spec_of_wp (entryProgForBody Captured.program 0)
      { args := [Spec.u64Val 5, Spec.u64Val 1, Spec.u64Val 4, Spec.u64Val 99] } 64
      (fun o => o = Spec.boolRet true) (wpProg_of_execProg execHigherTerm)
  have ⟨p2, t2, _, r2, e2⟩ :=
    wellFormed_and_spec_of_wp (entryProgForBody Captured.program 0)
      { args := [Spec.u64Val 4, Spec.u64Val 99, Spec.u64Val 5, Spec.u64Val 1] } 64
      (fun o => o = Spec.boolRet false) (wpProg_of_execProg execLowerTerm)
  have ⟨p3, t3, _, r3, e3⟩ :=
    wellFormed_and_spec_of_wp (entryProgForBody Captured.program 0)
      { args := [Spec.u64Val 4, Spec.u64Val 10, Spec.u64Val 4, Spec.u64Val 10] } 64
      (fun o => o = Spec.boolRet true) (wpProg_of_execProg execEqTermGe)
  have ⟨p4, t4, _, r4, e4⟩ :=
    wellFormed_and_spec_of_wp (entryProgForBody Captured.program 0)
      { args := [Spec.u64Val 4, Spec.u64Val 9, Spec.u64Val 4, Spec.u64Val 10] } 64
      (fun o => o = Spec.boolRet false) (wpProg_of_execProg execEqTermLt)
  exact ⟨⟨p1, t1, e1 ▸ r1⟩, ⟨p2, t2, e2 ▸ r2⟩, ⟨p3, t3, e3 ▸ r3⟩, ⟨p4, t4, e4 ▸ r4⟩⟩

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, totalCorrectness⟩
  intro id body found
  cases id with
  | zero =>
      have same : Captured.program.bodies[0] = body := Option.some.inj found
      subst body
      exact AutoProve.bodyVerified_of_autoVerifyAcyclic rfl rfl rfl
  | succ id => cases found

end Proof
