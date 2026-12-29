import PeanisBridge.TraceSequentInsert
namespace PeanisBridge.TraceSequentPropositional
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode PeanisBridge.TracePAFormula PeanisBridge.TracePropCombinators PeanisBridge.TracePropComplete PeanisBridge.TracePropEntailment PeanisBridge.TraceNNFLogic PeanisBridge.TraceNNFExact PeanisBridge.TraceSequentFold PeanisBridge.TraceSequentLogic PeanisBridge.TraceSequentInitial PeanisBridge.TraceSequentInsert
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
local infixr:30 " ⟶ " => TForm.imp

theorem provableInsert {s p : V} (hs : IsFormulaSet ℒₒᵣ s) (hp : IsSemiformula ℒₒᵣ 0 p) (h : ProvableCode (sequentCode (insert p s))) : ProvableCode (orCode (sigmaFormulaCode 0 p) (sequentCode s)) :=
  provableMP (sequentForm (IsFormulaSet.insert_iff.mpr ⟨hp,hs⟩)) (paOr (paFormulaTrace 0 _ hp.isUFormula) (sequentForm hs)) (sequentInsert hs hp).1 h

theorem sequentAnd {s p q : V} (hs : IsFormulaSet ℒₒᵣ s) (hm : p ^⋏ q∈s) (hdp : ProvableCode (sequentCode (insert p s))) (hdq : ProvableCode (sequentCode (insert q s))) : ProvableCode (sequentCode s) := by
  obtain ⟨hp,hq⟩ := IsSemiformula.and.mp (hs _ hm)
  have hpF := paFormulaTrace 0 _ hp.isUFormula
  have hqF := paFormulaTrace 0 _ hq.isUFormula
  have hsF := sequentForm hs
  have h₁ := provableInsert hs hp hdp
  have h₂ := provableInsert hs hq hdq
  have h₃ := sequentMember hs hm
  rw [sigmaFormulaCode_and _ hp.isUFormula hq.isUFormula] at h₃
  let ρ := rho4 (sigmaFormulaCode 0 p) (sigmaFormulaCode 0 q) (sequentCode s) (sequentCode s)
  have H := rho4Good hpF hqF hsF hsF
  have h := autoProp ρ H [a.disj c,b.disj c,(a.conj b)⟶c] c
    (by intro t ht; simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
        rcases ht with rfl|rfl|rfl
        · simpa [ρ,rho4] using h₁
        · simpa [ρ,rho4] using h₂
        · simpa [ρ,rho4,ImpValid] using h₃)
    (by intro v; cases h0:v 0 <;> cases h1:v 1 <;> cases h2:v 2 <;> simp [foldImp,TForm.evalBool,TForm.neg,TForm.conj,TForm.disj,h0,h1,h2])
  simpa [ρ,rho4] using h

theorem sequentOr {s p q : V} (hs : IsFormulaSet ℒₒᵣ s) (hm : p ^⋎ q∈s) (hd : ProvableCode (sequentCode (insert p (insert q s)))) : ProvableCode (sequentCode s) := by
  obtain ⟨hp,hq⟩ := IsSemiformula.or.mp (hs _ hm)
  have hpF := paFormulaTrace 0 _ hp.isUFormula
  have hqF := paFormulaTrace 0 _ hq.isUFormula
  have hsF := sequentForm hs
  have hqs := IsFormulaSet.insert_iff.mpr ⟨hq,hs⟩
  have h₁ := provableInsert hqs hp hd
  have h₂ := provableMP (paOr hpF (sequentForm hqs)) (paOr hpF (paOr hqF hsF)) (orMono hpF (sequentForm hqs) hpF (paOr hqF hsF) (impRefl hpF) (sequentInsert hs hq).1) h₁
  have h₃ := sequentMember hs hm
  rw [sigmaFormulaCode_or _ hp.isUFormula hq.isUFormula] at h₃
  let ρ := rho4 (sigmaFormulaCode 0 p) (sigmaFormulaCode 0 q) (sequentCode s) (sequentCode s)
  have H := rho4Good hpF hqF hsF hsF
  have h := autoProp ρ H [a.disj (b.disj c),(a.disj b)⟶c] c
    (by intro t ht; simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht; rcases ht with rfl|rfl
        · simpa [ρ,rho4] using h₂
        · simpa [ρ,rho4,ImpValid] using h₃)
    (by intro v; cases h0:v 0 <;> cases h1:v 1 <;> cases h2:v 2 <;> simp [foldImp,TForm.evalBool,TForm.neg,TForm.disj,h0,h1,h2])
  simpa [ρ,rho4] using h

theorem sequentCut {s p : V} (hs : IsFormulaSet ℒₒᵣ s) (hp : IsSemiformula ℒₒᵣ 0 p) (hdp : ProvableCode (sequentCode (insert p s))) (hdn : ProvableCode (sequentCode (insert (neg ℒₒᵣ p) s))) : ProvableCode (sequentCode s) := by
  have hpF := paFormulaTrace 0 _ hp.isUFormula
  have hnF := paFormulaTrace 0 _ hp.neg.isUFormula
  have hsF := sequentForm hs
  have h₁ := provableInsert hs hp hdp
  have h₂ := provableInsert hs hp.neg hdn
  have h₃ := provableMP (paOr hnF hsF) (paOr (paNeg hpF) hsF) (orMono hnF hsF (paNeg hpF) hsF (negExact hp).1 (impRefl hsF)) h₂
  let ρ := rho4 (sigmaFormulaCode 0 p) (sequentCode s) (sequentCode s) (sequentCode s)
  have H := rho4Good hpF hsF hsF hsF
  have h := autoProp ρ H [a.disj b,a.neg.disj b] b
    (by intro t ht; simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht; rcases ht with rfl|rfl
        · simpa [ρ,rho4] using h₁
        · simpa [ρ,rho4] using h₃)
    (by intro v; cases h0:v 0 <;> cases h1:v 1 <;> simp [foldImp,TForm.evalBool,TForm.neg,TForm.disj,h0,h1])
  simpa [ρ,rho4] using h
end PeanisBridge.TraceSequentPropositional
