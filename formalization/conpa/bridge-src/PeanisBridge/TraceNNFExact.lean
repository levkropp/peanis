import PeanisBridge.TraceNNFLogic
namespace PeanisBridge.TraceNNFExact
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceHasAtom PeanisBridge.TracePAFormula PeanisBridge.TraceGenEmpty PeanisBridge.TraceReopenFormula PeanisBridge.TraceQuantifierLogic PeanisBridge.TracePropEntailment PeanisBridge.TraceNNFLogic PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def NegMotive (n _w p _q : V) : Prop := EquivalentCode (sigmaFormulaCode n (neg ℒₒᵣ p)) (negCode (sigmaFormulaCode n p))
instance negMotiveDefinable : 𝚺ᴬ₁-Relation₄ (NegMotive : V→V→V→V→Prop) := by
  unfold NegMotive EquivalentCode ImpValid negCode impCode forkV; definability

theorem negMotiveAll : ∀ {n p w : V}, IsSemiformula ℒₒᵣ n p → NegMotive n w p (subst ℒₒᵣ w p) := by
  apply semiformula_subst_induction (L:=ℒₒᵣ) (P:=NegMotive)
  · exact negMotiveDefinable
  · intro n w k R v hR hv
    unfold NegMotive
    rw [neg_rel hR hv.isUTerm,sigmaFormulaCode_nrel _ hR hv.isUTerm,sigmaFormulaCode_rel _ hR hv.isUTerm]
    exact equivRefl (paNeg (paRelCode n k R v hR hv.isUTerm))
  · intro n w k R v hR hv
    unfold NegMotive
    rw [neg_nrel hR hv.isUTerm,sigmaFormulaCode_rel _ hR hv.isUTerm,sigmaFormulaCode_nrel _ hR hv.isUTerm]
    exact doubleNegEquiv (paRelCode n k R v hR hv.isUTerm)
  · intro n w
    unfold NegMotive
    rw [neg_verum,sigmaFormulaCode_falsum,sigmaFormulaCode_verum]
    exact trueNegEquiv
  · intro n w
    unfold NegMotive
    rw [neg_falsum,sigmaFormulaCode_verum,sigmaFormulaCode_falsum]
    exact equivRefl (paNeg paBot)
  · intro n w p q hp hq ihp ihq
    unfold NegMotive at *
    rw [neg_and hp.isUFormula hq.isUFormula,sigmaFormulaCode_and _ hp.isUFormula hq.isUFormula,
      sigmaFormulaCode_or _ hp.neg.isUFormula hq.neg.isUFormula]
    exact andNegEquiv (paFormulaTrace n _ hp.isUFormula) (paFormulaTrace n _ hq.isUFormula)
      (paFormulaTrace n _ hp.neg.isUFormula) (paFormulaTrace n _ hq.neg.isUFormula) ihp ihq
  · intro n w p q hp hq ihp ihq
    unfold NegMotive at *
    rw [neg_or hp.isUFormula hq.isUFormula,sigmaFormulaCode_or _ hp.isUFormula hq.isUFormula,
      sigmaFormulaCode_and _ hp.neg.isUFormula hq.neg.isUFormula]
    exact orNegEquiv (paFormulaTrace n _ hp.isUFormula) (paFormulaTrace n _ hq.isUFormula)
      (paFormulaTrace n _ hp.neg.isUFormula) (paFormulaTrace n _ hq.neg.isUFormula) ihp ihq
  · intro n w p hp ih
    unfold NegMotive at *
    rw [neg_all hp.isUFormula,sigmaFormulaCode_ex _ hp.neg.isUFormula,sigmaFormulaCode_all _ hp.isUFormula]
    have hP := paFormulaTrace (n+1) _ hp.isUFormula
    have hN := paFormulaTrace (n+1) _ hp.neg.isUFormula
    obtain ⟨P',hRP⟩ := reopenFormula hp
    obtain ⟨N',hRN⟩ := reopenFormula hp.neg
    have h₁ := equivNeg hN (paNeg hP) ih
    have h₂ := equivTrans (paNeg hN) (paNeg (paNeg hP)) hP h₁ (equivSymm (doubleNegEquiv hP))
    have h₃ := equivAll (reopenNeg hRN) hRP h₂
    exact equivNeg (paAll (paNeg hN)) (paAll hP) h₃
  · intro n w p hp ih
    unfold NegMotive at *
    rw [neg_ex hp.isUFormula,sigmaFormulaCode_all _ hp.neg.isUFormula,sigmaFormulaCode_ex _ hp.isUFormula]
    have hP := paFormulaTrace (n+1) _ hp.isUFormula
    have hN := paFormulaTrace (n+1) _ hp.neg.isUFormula
    obtain ⟨P',hRP⟩ := reopenFormula hp
    obtain ⟨N',hRN⟩ := reopenFormula hp.neg
    have h₁ := equivAll hRN (reopenNeg hRP) ih
    exact equivTrans (paAll hN) (paAll (paNeg hP)) (paNeg (paNeg (paAll (paNeg hP)))) h₁ (doubleNegEquiv (paAll (paNeg hP)))

theorem negExact {n p : V} (hp : IsSemiformula ℒₒᵣ n p) : EquivalentCode (sigmaFormulaCode n (neg ℒₒᵣ p)) (negCode (sigmaFormulaCode n p)) :=
  negMotiveAll hp (w:=0)

theorem impExact {n p q : V} (hp : IsSemiformula ℒₒᵣ n p) (hq : IsSemiformula ℒₒᵣ n q) :
    EquivalentCode (sigmaFormulaCode n (imp ℒₒᵣ p q)) (impCode (sigmaFormulaCode n p) (sigmaFormulaCode n q)) := by
  unfold imp
  rw [sigmaFormulaCode_or _ hp.neg.isUFormula hq.isUFormula]
  exact impNNFEquiv (paFormulaTrace n _ hp.isUFormula) (paFormulaTrace n _ hq.isUFormula) (paFormulaTrace n _ hp.neg.isUFormula) (negExact hp)
end PeanisBridge.TraceNNFExact
