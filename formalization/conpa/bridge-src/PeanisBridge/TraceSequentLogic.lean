import PeanisBridge.TraceSequentFold
namespace PeanisBridge.TraceSequentLogic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.InverseTermCode PeanisBridge.TracePAFormula PeanisBridge.TracePropCombinators PeanisBridge.TracePropComplete PeanisBridge.TracePropEntailment PeanisBridge.TraceNNFLogic PeanisBridge.TraceSequentFold PeanisBridge.TracePlusInduction PeanisBridge.TraceRootReadback PeanisBridge.InverseFormulaCode
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
local infixr:30 " ⟶ " => TForm.imp

theorem orLeft {p q : V} (hp : PAForm p) (hq : PAForm q) : ImpValid p (orCode p q) := by
  let ρ := rho4 p q p p
  have r := tautology ρ (rho4Good hp hq hp hp) (a⟶a.disj b) (by intro v; cases h0:v 0 <;> cases h1:v 1 <;> simp [TForm.evalBool,TForm.disj,TForm.neg,h0,h1])
  exact ⟨_,by simpa [ρ,rho4] using r⟩

theorem orRight {p q : V} (hp : PAForm p) (hq : PAForm q) : ImpValid q (orCode p q) := by
  let ρ := rho4 p q p p
  have r := tautology ρ (rho4Good hp hq hp hp) (b⟶a.disj b) (by intro v; cases h0:v 0 <;> cases h1:v 1 <;> simp [TForm.evalBool,TForm.disj,TForm.neg,h0,h1])
  exact ⟨_,by simpa [ρ,rho4] using r⟩

theorem orMono {p q p' q' : V} (hp : PAForm p) (hq : PAForm q) (hp' : PAForm p') (hq' : PAForm q') (h₁ : ImpValid p p') (h₂ : ImpValid q q') : ImpValid (orCode p q) (orCode p' q') := by
  let ρ := rho4 p q p' q'
  have h := autoProp ρ (rho4Good hp hq hp' hq') [a⟶c,b⟶d] ((a.disj b)⟶(c.disj d))
    (by intro t ht; simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht; rcases ht with rfl|rfl
        · simpa [ρ,rho4,ImpValid] using h₁
        · simpa [ρ,rho4,ImpValid] using h₂)
    (by intro v; cases h0:v 0 <;> cases h1:v 1 <;> cases h2:v 2 <;> cases h3:v 3 <;> simp [foldImp,TForm.evalBool,TForm.disj,TForm.neg,h0,h1,h2,h3])
  simpa [ρ,rho4,ImpValid] using h

theorem provableMP {p q : V} (hp : PAForm p) (hq : PAForm q) (h₁ : ImpValid p q) (h₂ : ProvableCode p) : ProvableCode q := by
  obtain ⟨d,hd⟩ := h₁
  obtain ⟨e,he⟩ := h₂
  exact ⟨_,emptyApp hp hq hd he⟩

theorem seqAccMono {s t : V} (hs : IsFormulaSet ℒₒᵣ s) (ht : IsFormulaSet ℒₒᵣ t) (hsub : s⊆t) (k : V) : ImpValid (seqAcc s k) (seqAcc t k) := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => unfold ImpValid impCode forkV; definability
  | zero => simpa using (impRefl (paBot (V:=V)))
  | succ k ih =>
    have hsk := seqAccForm hs k
    have htk := seqAccForm ht k
    rw [seqAcc_succ,seqAcc_succ]
    by_cases hm : k∈s
    · have hm' := hsub hm
      have hp : PAForm (sigmaFormulaCode 0 k) := paFormulaTrace 0 _ (hs k hm).isUFormula
      simpa [hm,hm'] using orMono hp hsk hp htk (impRefl hp) ih
    · by_cases hm' : k∈t
      · have hp : PAForm (sigmaFormulaCode 0 k) := paFormulaTrace 0 _ (ht k hm').isUFormula
        simpa [hm,hm'] using impTrans hsk htk (paOr hp htk) ih (orRight hp htk)
      · simpa [hm,hm'] using ih

theorem seqAccMember {s p : V} (hs : IsFormulaSet ℒₒᵣ s) (hm : p∈s) (k : V) : p<k → ImpValid (sigmaFormulaCode 0 p) (seqAcc s k) := by
  have hp : PAForm (sigmaFormulaCode 0 p) := paFormulaTrace 0 _ (hs p hm).isUFormula
  induction k using ISigma1.sigma1_succ_induction with
  | hP => unfold ImpValid impCode forkV; definability
  | zero => intro h; exact False.elim (not_lt_zero h)
  | succ k ih =>
    intro h
    have hsk := seqAccForm hs k
    have hle := lt_succ_iff_le.mp h
    rcases lt_or_eq_of_le hle with hl | he
    · rw [seqAcc_succ]
      by_cases hk : k∈s
      · have hform : PAForm (sigmaFormulaCode 0 k) := paFormulaTrace 0 _ (hs k hk).isUFormula
        simpa [hk] using impTrans hp hsk (paOr hform hsk) (ih hl) (orRight hform hsk)
      · simpa [hk] using ih hl
    · subst k; simpa [seqAcc_succ,hm] using orLeft hp (seqAccForm hs p)

theorem sequentMember {s p : V} (hs : IsFormulaSet ℒₒᵣ s) (hm : p∈s) : ImpValid (sigmaFormulaCode 0 p) (sequentCode s) := seqAccMember hs hm s (lt_of_mem hm)

theorem sequentRoot {s p w : V} (hs : IsFormulaSet ℒₒᵣ s) (hp : p∈s) (hσ : (ℒₒᵣ).IsSentence p) (hw : 𝗣𝗔.IsAxiomWitness w p) : ProvableCode (sequentCode s) :=
  provableMP (paFormulaTrace 0 _ hσ.1.isUFormula) (sequentForm hs) (sequentMember hs hp) (canonicalRootProvable hw hσ)
end PeanisBridge.TraceSequentLogic
