import PeanisBridge.TraceSequentLogic
namespace PeanisBridge.TraceSequentInitial
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TracePAFormula PeanisBridge.TracePropCombinators PeanisBridge.TracePropComplete PeanisBridge.TracePropEntailment PeanisBridge.TraceNNFLogic PeanisBridge.TraceNNFExact PeanisBridge.TraceSequentFold PeanisBridge.TraceSequentLogic PeanisBridge.InverseFormulaCode
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
local infixr:30 " ⟶ " => TForm.imp

theorem sequentMono {s t : V} (hs : IsFormulaSet ℒₒᵣ s) (ht : IsFormulaSet ℒₒᵣ t) (hsub : s⊆t) : ImpValid (sequentCode s) (sequentCode t) := by
  have h := seqAccMono hs ht hsub (s+t)
  rw [seqAccStable s s le_rfl t,add_comm s t,seqAccStable t t le_rfl s] at h
  exact h

theorem sequentWeakening {s t : V} (hs : IsFormulaSet ℒₒᵣ s) (ht : IsFormulaSet ℒₒᵣ t) (hsub : s⊆t) (h : ProvableCode (sequentCode s)) : ProvableCode (sequentCode t) :=
  provableMP (sequentForm hs) (sequentForm ht) (sequentMono hs ht hsub) h

theorem sequentAxL {s p : V} (hs : IsFormulaSet ℒₒᵣ s) (hp : p∈s) (hn : neg ℒₒᵣ p∈s) : ProvableCode (sequentCode s) := by
  have hf : IsSemiformula ℒₒᵣ 0 p := hs p hp
  have hP : PAForm (sigmaFormulaCode 0 p) := paFormulaTrace 0 _ hf.isUFormula
  have hN : PAForm (sigmaFormulaCode 0 (neg ℒₒᵣ p)) := paFormulaTrace 0 _ hf.neg.isUFormula
  have hS := sequentForm hs
  have h₁ := sequentMember hs hp
  have h₂ := impTrans (paNeg hP) hN hS (negExact hf).2 (sequentMember hs hn)
  let ρ := rho4 (sigmaFormulaCode 0 p) (sequentCode s) (sequentCode s) (sequentCode s)
  have h := autoProp ρ (rho4Good hP hS hS hS) [a⟶b,a.neg⟶b] b
    (by intro t ht; simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht; rcases ht with rfl|rfl
        · simpa [ρ,rho4,ImpValid] using h₁
        · simpa [ρ,rho4,ImpValid] using h₂)
    (by intro v; cases h0:v 0 <;> cases h1:v 1 <;> simp [foldImp,TForm.evalBool,TForm.neg,h0,h1])
  simpa [ρ,rho4] using h

theorem sequentVerum {s : V} (hs : IsFormulaSet ℒₒᵣ s) (hp : (^⊤ : V)∈s) : ProvableCode (sequentCode s) := by
  have h := sequentMember hs hp
  rw [sigmaFormulaCode_verum] at h
  exact provableMP (paImp paBot paBot) (sequentForm hs) h (impRefl paBot)
end PeanisBridge.TraceSequentInitial
