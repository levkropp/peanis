import PeanisBridge.TraceSequentShiftProof
import PeanisBridge.TraceSequentExs
namespace PeanisBridge.TraceCanonicalDerivation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode PeanisBridge.TracePAFormula PeanisBridge.TracePropEntailment PeanisBridge.TraceSequentFold PeanisBridge.TraceSequentLogic PeanisBridge.TraceSequentInitial PeanisBridge.TraceSequentInsert PeanisBridge.TraceSequentElim PeanisBridge.TraceSequentPropositional PeanisBridge.TraceSequentAll PeanisBridge.TraceSequentExs PeanisBridge.TraceSequentShiftProof
open PeanisBridge.TraceGenEmpty PeanisBridge.TraceProofAtoms PeanisBridge.TraceFormulaScope PeanisBridge.TraceModelRelation
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
local instance sequentCodeDefinable : 𝚺ᴬ₁-Function₁ (sequentCode : V→V) := by unfold sequentCode; definability

/-- Every Foundation canonical PA derivation, including nonstandard coded
derivations in an arbitrary model of IΣ1, yields an actual Peanis proof
witness of the numeric translation of its whole one-sided sequent. -/
theorem canonicalDerivationProvable {d : V} (hd : Derivation (𝗣𝗔) d) :
    ProvableCode (sequentCode (fstIdx d)) := by
  induction hd using Bootstrapping.Derivation.induction1 𝚺 with
  | definable =>
    unfold ProvableCode
    definability
  | hAxL s hs p hp hn => simpa using sequentAxL hs hp hn
  | hVerumIntro s hs hv => simpa using sequentVerum hs hv
  | hAnd s hs p q dp dq hpq hdp hdq ihp ihq =>
    rw [hdp.1] at ihp
    rw [hdq.1] at ihq
    simpa using sequentAnd hs hpq ihp ihq
  | hOr s hs p q d hpq hd ih =>
    rw [hd.1] at ih
    simpa using sequentOr hs hpq ih
  | hAll s hs p d hp hd ih =>
    rw [hd.1] at ih
    simpa using sequentAll hs hp ih
  | hExs s hs p t d hp ht hd ih =>
    rw [hd.1] at ih
    simpa using sequentExs hs hp ht ih
  | hWk s hs d h hd ih =>
    simpa using sequentWeakening hd.isFormulaSet hs h ih
  | hShift s hs d h hd ih =>
    subst s
    simpa using sequentShiftRule hd.isFormulaSet ih
  | hCut s hs p d1 d2 hd1 hd2 ih1 ih2 =>
    have hp : IsSemiformula ℒₒᵣ 0 p := hd1.isFormulaSet p (by simp)
    rw [hd1.1] at ih1
    rw [hd2.1] at ih2
    simpa using sequentCut hs hp ih1 ih2
  | hRoot s hs p w hp hσ hw => simpa using sequentRoot hs hp hσ hw

/-- Canonical arithmetic provability transfers to the literal Peanis
translation of a singleton sequent. -/
theorem canonicalProvableCode {p : V} (h : Provable (𝗣𝗔) p) :
    ProvableCode (sigmaFormulaCode 0 p) := by
  obtain ⟨d,hd⟩ := h
  have hs := hd.isFormulaSet
  have hp : IsSemiformula ℒₒᵣ 0 p := hs p (by simp)
  have hD := canonicalDerivationProvable hd.2
  rw [hd.1] at hD
  have hform := paFormulaTrace 0 _ hp.isUFormula
  have himp := sequentElim hs hform (by
    intro q hq
    have he : q=p := by simpa using hq
    subst q
    exact impRefl hform)
  exact provableMP (sequentForm hs) hform himp hD

theorem canonicalProvableTrace {p : V} (h : Provable (𝗣𝗔) p) (hc : (ℒₒᵣ).IsSentence p) :
    ∃ d a b k : V, traceRel 0 (sigmaFormulaCode 0 p) d a b k := by
  obtain ⟨d,hd⟩ := canonicalProvableCode h
  have hp : IsSemiformula ℒₒᵣ 0 p := hc.1
  have hfree : FormulaFreeBound 0 p := by
    intro x hx hm
    rw [hc.freeVariables_eq] at hm
    simp at hm
  have hs := scopeFormulaTrace 0 0 0 p hp hfree
  obtain ⟨a,b,k,h⟩ := acceptClosedTraceRel hd (by simpa using hs)
  exact ⟨d,a,b,k,h⟩

end PeanisBridge.TraceCanonicalDerivation

