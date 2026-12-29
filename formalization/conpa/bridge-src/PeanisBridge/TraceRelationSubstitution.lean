import PeanisBridge.TraceFormulaSubRules

namespace PeanisBridge.TraceRelationSubstitution
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Arithmetic (isRel_iff_LOR eqIndex ltIndex)
open PeanisBridge.TraceHasAtom PeanisBridge.TraceTermSyntax PeanisBridge.TraceTermScope PeanisBridge.TraceFormulaScope PeanisBridge.TraceFormulaScopeRules PeanisBridge.TraceTermSubRules PeanisBridge.TraceFormulaSubRules PeanisBridge.TraceBoundedTermMap
open PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem subRelCode {s n m w F k R v : V} (hm : BoundedTermMap s n m w F) (hR : (ℒₒᵣ).IsRel k R)
    (hv : IsSemitermVec ℒₒᵣ k n v)
    (hb : ∀ x : V, x ∈ listUnion (termFreeVariablesVec ℒₒᵣ k v) → x<F) :
    FSub s (relCode n R v) (relCode m R (termSubstVec ℒₒᵣ k w v)) := by
  have hs := hm.1
  have hw := hm.2.1
  rcases isRel_iff_LOR.mp hR with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · change FSub s (relCode n (eqIndex:V) v) (relCode m (eqIndex:V) (termSubstVec ℒₒᵣ 2 w v))
    simp [relCode,nth_termSubstVec hv.isUTerm (by norm_num : (0:V)<2),nth_termSubstVec hv.isUTerm (by norm_num : (1:V)<2)]
    have ha := hv.nth (by norm_num : (0:V)<2)
    have hc := hv.nth (by norm_num : (1:V)<2)
    have hsa := boundedTermSubstitutionTrace hm ha (termBoundFromVector hv.isUTerm (by norm_num : (0:V)<2) hb)
    have hsc := boundedTermSubstitutionTrace hm hc (termBoundFromVector hv.isUTerm (by norm_num : (1:V)<2) hb)
    exact subEqTrace hs (hasTermTrace n _ ha.isUTerm) (hasTermTrace n _ hc.isUTerm)
      (hasTermTrace m _ (hw.termSubst ha).isUTerm) (hasTermTrace m _ (hw.termSubst hc).isUTerm) hsa hsc
  · change FSub s (relCode n (ltIndex:V) v) (relCode m (ltIndex:V) (termSubstVec ℒₒᵣ 2 w v))
    have hn : (ltIndex:V) ≠ (eqIndex:V) := by simp [ltIndex,eqIndex]
    simp [relCode,hn,nth_termSubstVec hv.isUTerm (by norm_num : (0:V)<2),nth_termSubstVec hv.isUTerm (by norm_num : (1:V)<2)]
    have ha := hv.nth (by norm_num : (0:V)<2)
    have hc := hv.nth (by norm_num : (1:V)<2)
    have hba := freeBoundTermBShift ha.isUTerm (termBoundFromVector hv.isUTerm (by norm_num : (0:V)<2) hb)
    have hbc := freeBoundTermBShift hc.isUTerm (termBoundFromVector hv.isUTerm (by norm_num : (1:V)<2) hb)
    have hsa := boundedTermSubstitutionTrace (liftBoundedTermMap hm) ha.termBShift hba
    have hsc := boundedTermSubstitutionTrace (liftBoundedTermMap hm) hc.termBShift hbc
    rw [substs_qVec_bShift ha hw] at hsa
    rw [substs_qVec_bShift hc hw] at hsc
    exact subLessTrace hs (hasTermTrace (n+1) _ ha.isUTerm.termBShift) (hasTermTrace (n+1) _ hc.isUTerm.termBShift)
      (hasTermTrace (m+1) _ (hw.termSubst ha).isUTerm.termBShift) (hasTermTrace (m+1) _ (hw.termSubst hc).isUTerm.termBShift) hsa hsc
end PeanisBridge.TraceRelationSubstitution
