import PeanisBridge.TraceSequentInsert
namespace PeanisBridge.TraceSequentElim
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode PeanisBridge.TracePAFormula PeanisBridge.TracePropCombinators PeanisBridge.TracePropComplete PeanisBridge.TracePropEntailment PeanisBridge.TraceNNFLogic PeanisBridge.TraceSequentFold PeanisBridge.TraceSequentLogic PeanisBridge.TraceSequentInitial PeanisBridge.TraceSequentInsert
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
local infixr:30 " ⟶ " => TForm.imp

theorem orElim {p q r : V} (hp : PAForm p) (hq : PAForm q) (hr : PAForm r)
    (h₁ : ImpValid p r) (h₂ : ImpValid q r) : ImpValid (orCode p q) r := by
  let ρ := rho4 p q r r
  have h := autoProp ρ (rho4Good hp hq hr hr) [a⟶c,b⟶c] ((a.disj b)⟶c)
    (by intro t ht; simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht; rcases ht with rfl|rfl
        · simpa [ρ,rho4,ImpValid] using h₁
        · simpa [ρ,rho4,ImpValid] using h₂)
    (by intro v; cases h0:v 0 <;> cases h1:v 1 <;> cases h2:v 2 <;> simp [foldImp,TForm.evalBool,TForm.disj,TForm.neg,h0,h1,h2])
  simpa [ρ,rho4,ImpValid] using h

theorem botImplies {p : V} (hp : PAForm p) : ImpValid 0 p := by
  let ρ := rho4 p p p p
  have h := tautology ρ (rho4Good hp hp hp hp) (TForm.bot⟶a)
    (by intro v; cases h0:v 0 <;> simp [TForm.evalBool,h0])
  exact ⟨_,by simpa [ρ,rho4] using h⟩

theorem seqAccElim {s q : V} (hs : IsFormulaSet ℒₒᵣ s) (hq : PAForm q)
    (h : ∀ p∈s, ImpValid (sigmaFormulaCode 0 p) q) (k : V) : ImpValid (seqAcc s k) q := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => unfold ImpValid impCode forkV; definability
  | zero => simpa using botImplies hq
  | succ k ih =>
    rw [seqAcc_succ]
    split_ifs with hk
    · exact orElim (paFormulaTrace 0 _ (hs _ hk).isUFormula) (seqAccForm hs k) hq (h k hk) ih
    · exact ih

theorem sequentElim {s q : V} (hs : IsFormulaSet ℒₒᵣ s) (hq : PAForm q)
    (h : ∀ p∈s, ImpValid (sigmaFormulaCode 0 p) q) : ImpValid (sequentCode s) q :=
  seqAccElim hs hq h s

end PeanisBridge.TraceSequentElim
