import PeanisBridge.TraceFreeShiftTerm
import PeanisBridge.TraceFormulaSubRules
namespace PeanisBridge.TraceFreeShiftFormula
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Arithmetic (isRel_iff_LOR eqIndex ltIndex)
open PeanisBridge.TraceHasAtom PeanisBridge.TraceTermSyntax PeanisBridge.TraceTermSubRules PeanisBridge.TraceFormulaSubRules PeanisBridge.TraceNumSub PeanisBridge.TraceTermUp PeanisBridge.TraceLiftIteration PeanisBridge.TraceStepMapAgreement PeanisBridge.TraceFreeShiftTerm PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode PeanisBridge.TracePAFormula
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem freeShiftRel (n k R v : V) (hR : (ℒₒᵣ).IsRel k R) (hv : IsSemitermVec ℒₒᵣ k n v) :
    FSub (iterS 0 n) (relCode n R v) (relCode n R (termShiftVec ℒₒᵣ k v)) := by
  have hs := iterSort (V:=V) upSort n
  rcases isRel_iff_LOR.mp hR with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · change FSub (iterS 0 n) (relCode n (eqIndex:V) v) (relCode n (eqIndex:V) (termShiftVec ℒₒᵣ 2 v))
    simp [relCode,nth_termShiftVec hv.isUTerm (by norm_num : (0:V)<2),nth_termShiftVec hv.isUTerm (by norm_num : (1:V)<2)]
    have ha := hv.nth (by norm_num : (0:V)<2)
    have hb := hv.nth (by norm_num : (1:V)<2)
    exact subEqTrace hs (hasTermTrace n _ ha.isUTerm) (hasTermTrace n _ hb.isUTerm)
      (hasTermTrace n _ ha.isUTerm.termShift) (hasTermTrace n _ hb.isUTerm.termShift) (freeShiftTerm n _ ha) (freeShiftTerm n _ hb)
  · change FSub (iterS 0 n) (relCode n (ltIndex:V) v) (relCode n (ltIndex:V) (termShiftVec ℒₒᵣ 2 v))
    have hn : (ltIndex:V) ≠ (eqIndex:V) := by simp [ltIndex,eqIndex]
    simp [relCode,hn,nth_termShiftVec hv.isUTerm (by norm_num : (0:V)<2),nth_termShiftVec hv.isUTerm (by norm_num : (1:V)<2)]
    have ha := hv.nth (by norm_num : (0:V)<2)
    have hb := hv.nth (by norm_num : (1:V)<2)
    rw [termBShift_termShift ha,termBShift_termShift hb]
    have hsa := freeShiftTerm (n+1) _ ha.termBShift
    have hsb := freeShiftTerm (n+1) _ hb.termBShift
    rw [iterS_succ] at hsa hsb
    exact subLessTrace hs (hasTermTrace (n+1) _ ha.isUTerm.termBShift) (hasTermTrace (n+1) _ hb.isUTerm.termBShift)
      (hasTermTrace (n+1) _ ha.isUTerm.termBShift.termShift) (hasTermTrace (n+1) _ hb.isUTerm.termBShift.termShift) hsa hsb

theorem freeShiftFormula {n p : V} (hp : IsSemiformula ℒₒᵣ n p) :
    FSub (iterS 0 n) (sigmaFormulaCode n p) (sigmaFormulaCode n (shift ℒₒᵣ p)) := by
  induction hp using IsSemiformula.sigma1_structural_induction with
  | definable => definability
  | rel n k R v hr hv =>
    rw [shift_rel hr hv.isUTerm,sigmaFormulaCode_rel _ hr hv.isUTerm,sigmaFormulaCode_rel _ hr hv.termShiftVec.isUTerm]
    exact freeShiftRel n k R v hr hv
  | nrel n k R v hr hv =>
    rw [shift_nrel hr hv.isUTerm,sigmaFormulaCode_nrel _ hr hv.isUTerm,sigmaFormulaCode_nrel _ hr hv.termShiftVec.isUTerm]
    exact subNegTrace (iterSort upSort n) (freeShiftRel n k R v hr hv)
  | verum n =>
    rw [shift_verum,sigmaFormulaCode_verum]
    exact subImpTrace (iterSort upSort n) (subBotTrace (iterSort upSort n)) (subBotTrace (iterSort upSort n))
  | falsum n =>
    rw [shift_falsum,sigmaFormulaCode_falsum]
    exact subBotTrace (iterSort upSort n)
  | and n p q hp hq ihp ihq =>
    rw [shift_and hp.isUFormula hq.isUFormula,sigmaFormulaCode_and _ hp.isUFormula hq.isUFormula,sigmaFormulaCode_and _ hp.isUFormula.shift hq.isUFormula.shift]
    exact subAndTrace (iterSort upSort n) ihp ihq
  | or n p q hp hq ihp ihq =>
    rw [shift_or hp.isUFormula hq.isUFormula,sigmaFormulaCode_or _ hp.isUFormula hq.isUFormula,sigmaFormulaCode_or _ hp.isUFormula.shift hq.isUFormula.shift]
    exact subOrTrace (iterSort upSort n) ihp ihq
  | all n p hp ih =>
    rw [shift_all hp.isUFormula,sigmaFormulaCode_all _ hp.isUFormula,sigmaFormulaCode_all _ hp.isUFormula.shift]
    rw [iterS_succ] at ih
    exact subAllTrace (iterSort upSort n) ih
  | exs n p hp ih =>
    rw [shift_exs hp.isUFormula,sigmaFormulaCode_ex _ hp.isUFormula,sigmaFormulaCode_ex _ hp.isUFormula.shift]
    rw [iterS_succ] at ih
    exact subExTrace (iterSort upSort n) ih
end PeanisBridge.TraceFreeShiftFormula
