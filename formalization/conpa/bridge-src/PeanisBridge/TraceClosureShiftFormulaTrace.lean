import PeanisBridge.TraceClosureShiftFormula
namespace PeanisBridge.TraceClosureShiftFormulaTrace
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Arithmetic (isRel_iff_LOR eqIndex ltIndex)
open PeanisBridge.TraceHasAtom PeanisBridge.TraceTermSyntax PeanisBridge.TraceTermSubRules PeanisBridge.TraceFormulaSubRules PeanisBridge.TraceNumSub PeanisBridge.TraceTermUp PeanisBridge.TraceLiftIteration PeanisBridge.TraceStepMapAgreement PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode PeanisBridge.TracePAFormula
open PeanisBridge.TraceClosureShiftNum PeanisBridge.TraceClosureShiftTerm PeanisBridge.TraceClosureShiftTermTrace PeanisBridge.TraceClosureShiftFormula
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem stageLift (n k : V) :
    atShiftS (k+1) (n+1+k) = forkV 5 (atShiftS (k+1) (n+k)) := by
  unfold atShiftS
  rw [show n+1+k=n+k+1 by ac_rfl,iterS_succ]

theorem closureStageRel (m n k R v : V) (hR : (ℒₒᵣ).IsRel k R) (hv : IsSemitermVec ℒₒᵣ k n v) :
    FSub (atShiftS (m+1) (n+m))
      (relCode n R (termStageVec (m+1) k v))
      (relCode n R (termStageVec m k v)) := by
  have hs := atShiftSort (m+1) (n+m)
  rcases isRel_iff_LOR.mp hR with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · change FSub (atShiftS (m+1) (n+m)) (relCode n (eqIndex:V) (termStageVec (m+1) 2 v)) (relCode n (eqIndex:V) (termStageVec m 2 v))
    simp [relCode,termStageVec_nth hv.isUTerm (by norm_num : (0:V)<2),termStageVec_nth hv.isUTerm (by norm_num : (1:V)<2)]
    have ha := hv.nth (by norm_num : (0:V)<2)
    have hb := hv.nth (by norm_num : (1:V)<2)
    exact subEqTrace hs (hasTermTrace n _ (termStageSemiterm (m+1) ha).isUTerm) (hasTermTrace n _ (termStageSemiterm (m+1) hb).isUTerm)
      (hasTermTrace n _ (termStageSemiterm m ha).isUTerm) (hasTermTrace n _ (termStageSemiterm m hb).isUTerm) (closureStageTerm m n _ ha) (closureStageTerm m n _ hb)
  · change FSub (atShiftS (m+1) (n+m)) (relCode n (ltIndex:V) (termStageVec (m+1) 2 v)) (relCode n (ltIndex:V) (termStageVec m 2 v))
    have hn : (ltIndex:V) ≠ (eqIndex:V) := by simp [ltIndex,eqIndex]
    simp [relCode,hn,termStageVec_nth hv.isUTerm (by norm_num : (0:V)<2),termStageVec_nth hv.isUTerm (by norm_num : (1:V)<2)]
    have ha := hv.nth (by norm_num : (0:V)<2)
    have hb := hv.nth (by norm_num : (1:V)<2)
    rw [termStageBShift (m+1) ha,termStageBShift (m+1) hb,termStageBShift m ha,termStageBShift m hb]
    have hsa := closureStageTerm m (n+1) _ ha.termBShift
    have hsb := closureStageTerm m (n+1) _ hb.termBShift
    rw [stageLift] at hsa hsb
    exact subLessTrace hs
      (hasTermTrace (n+1) _ (termStageSemiterm (m+1) ha.termBShift).isUTerm)
      (hasTermTrace (n+1) _ (termStageSemiterm (m+1) hb.termBShift).isUTerm)
      (hasTermTrace (n+1) _ (termStageSemiterm m ha.termBShift).isUTerm)
      (hasTermTrace (n+1) _ (termStageSemiterm m hb.termBShift).isUTerm) hsa hsb

/-- The actual checker substitution relation, not just equality after
semantic interpretation, for every model-internal formula and depth. -/
theorem closureStageFormula {m n p : V} (hp : IsSemiformula ℒₒᵣ n p) :
    FSub (atShiftS (m+1) (n+m)) (sigmaFormulaCode n (formulaStage (m+1) p))
      (sigmaFormulaCode n (formulaStage m p)) := by
  induction hp using IsSemiformula.sigma1_structural_induction with
  | definable => unfold atShiftS; definability
  | rel n k R v hr hv =>
    rw [formulaStage_rel hr hv.isUTerm,formulaStage_rel hr hv.isUTerm,
      sigmaFormulaCode_rel _ hr (termStageSemitermVec (m+1) hv).isUTerm,
      sigmaFormulaCode_rel _ hr (termStageSemitermVec m hv).isUTerm]
    exact closureStageRel m n k R v hr hv
  | nrel n k R v hr hv =>
    rw [formulaStage_nrel hr hv.isUTerm,formulaStage_nrel hr hv.isUTerm,
      sigmaFormulaCode_nrel _ hr (termStageSemitermVec (m+1) hv).isUTerm,
      sigmaFormulaCode_nrel _ hr (termStageSemitermVec m hv).isUTerm]
    exact subNegTrace (atShiftSort (m+1) (n+m)) (closureStageRel m n k R v hr hv)
  | verum n =>
    simp only [formulaStage_verum,sigmaFormulaCode_verum]
    exact subImpTrace (atShiftSort (m+1) (n+m)) (subBotTrace (atShiftSort (m+1) (n+m))) (subBotTrace (atShiftSort (m+1) (n+m)))
  | falsum n =>
    simp only [formulaStage_falsum,sigmaFormulaCode_falsum]
    exact subBotTrace (atShiftSort (m+1) (n+m))
  | and n p q hp hq ihp ihq =>
    rw [formulaStage_and hp.isUFormula hq.isUFormula,formulaStage_and hp.isUFormula hq.isUFormula,
      sigmaFormulaCode_and _ (formulaStageSemiformula (m+1) hp).isUFormula (formulaStageSemiformula (m+1) hq).isUFormula,
      sigmaFormulaCode_and _ (formulaStageSemiformula m hp).isUFormula (formulaStageSemiformula m hq).isUFormula]
    exact subAndTrace (atShiftSort (m+1) (n+m)) ihp ihq
  | or n p q hp hq ihp ihq =>
    rw [formulaStage_or hp.isUFormula hq.isUFormula,formulaStage_or hp.isUFormula hq.isUFormula,
      sigmaFormulaCode_or _ (formulaStageSemiformula (m+1) hp).isUFormula (formulaStageSemiformula (m+1) hq).isUFormula,
      sigmaFormulaCode_or _ (formulaStageSemiformula m hp).isUFormula (formulaStageSemiformula m hq).isUFormula]
    exact subOrTrace (atShiftSort (m+1) (n+m)) ihp ihq
  | all n p hp ih =>
    rw [formulaStage_all hp.isUFormula,formulaStage_all hp.isUFormula,
      sigmaFormulaCode_all _ (formulaStageSemiformula (m+1) hp).isUFormula,
      sigmaFormulaCode_all _ (formulaStageSemiformula m hp).isUFormula]
    rw [stageLift] at ih
    exact subAllTrace (atShiftSort (m+1) (n+m)) ih
  | exs n p hp ih =>
    rw [formulaStage_exs hp.isUFormula,formulaStage_exs hp.isUFormula,
      sigmaFormulaCode_ex _ (formulaStageSemiformula (m+1) hp).isUFormula,
      sigmaFormulaCode_ex _ (formulaStageSemiformula m hp).isUFormula]
    rw [stageLift] at ih
    exact subExTrace (atShiftSort (m+1) (n+m)) ih
end PeanisBridge.TraceClosureShiftFormulaTrace

