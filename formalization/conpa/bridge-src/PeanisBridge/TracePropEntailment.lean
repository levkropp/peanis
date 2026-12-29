import PeanisBridge.TracePropComplete
import PeanisBridge.TraceQuantifierLogic
namespace PeanisBridge.TracePropEntailment
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceHasAtom PeanisBridge.TracePAFormula PeanisBridge.TraceGenEmpty PeanisBridge.TraceLogicalProof PeanisBridge.TraceSpecProof PeanisBridge.TracePlusInduction PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode PeanisBridge.TracePropCombinators PeanisBridge.TracePropComplete
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def ProvableCode (p : V) : Prop := ∃ d : V, PAEmptyValid p d
instance provableCodeDefinable : 𝚺ᴬ₁-Predicate (ProvableCode : V→Prop) := by unfold ProvableCode; definability

def ImpValid (p q : V) : Prop := ProvableCode (impCode p q)
def EquivalentCode (p q : V) : Prop := ImpValid p q ∧ ImpValid q p
instance impValidDefinable : 𝚺ᴬ₁-Relation (ImpValid : V→V→Prop) := by unfold ImpValid impCode forkV; definability
instance equivalentCodeDefinable : 𝚺ᴬ₁-Relation (EquivalentCode : V→V→Prop) := by unfold EquivalentCode ImpValid impCode forkV; definability

def foldImp (ps : List TForm) (q : TForm) : TForm := ps.foldr TForm.imp q

theorem applyEntailment (ρ : Nat→V) (hρ : ∀ i, PAForm (ρ i)) (ps : List TForm) (q : TForm)
    (hPs : ∀ p∈ps, ProvableCode (p.eval ρ)) (h : ProvableCode ((foldImp ps q).eval ρ)) : ProvableCode (q.eval ρ) := by
  induction ps with
  | nil => exact h
  | cons p ps ih =>
    obtain ⟨dp,hp⟩ := hPs p (by simp)
    obtain ⟨df,hf⟩ := h
    apply ih (fun t ht=>hPs t (by simp [ht]))
    exact ⟨_,emptyApp (formEval ρ hρ p) (formEval ρ hρ (foldImp ps q)) hf hp⟩

theorem autoProp (ρ : Nat→V) (hρ : ∀ i, PAForm (ρ i)) (ps : List TForm) (q : TForm)
    (hPs : ∀ p∈ps, ProvableCode (p.eval ρ)) (h : ∀ v, TForm.evalBool v (foldImp ps q)=true) : ProvableCode (q.eval ρ) :=
  applyEntailment ρ hρ ps q hPs ⟨_,tautology ρ hρ (foldImp ps q) h⟩

theorem impRefl {p : V} (hp : PAForm p) : ImpValid p p := by
  exact ⟨_,tautology (fun _=>p) (fun _=>hp) (.imp (.atom 0) (.atom 0)) (by intro v; cases h:v 0 <;> simp [TForm.evalBool,h])⟩

theorem impTrans {p q r : V} (hp : PAForm p) (hq : PAForm q) (hr : PAForm r) (h₁ : ImpValid p q) (h₂ : ImpValid q r) : ImpValid p r := by
  let ρ : Nat→V := fun i=>if i=0 then p else if i=1 then q else r
  have hρ : ∀ i, PAForm (ρ i) := by intro i; unfold ρ; split_ifs <;> assumption
  have h := autoProp ρ hρ [.imp (.atom 0) (.atom 1),.imp (.atom 1) (.atom 2)] (.imp (.atom 0) (.atom 2))
    (by intro t ht; simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht; rcases ht with rfl|rfl <;> simpa [ρ,TForm.eval,ImpValid] using ‹ImpValid _ _›)
    (by intro v; cases h0:v 0 <;> cases h1:v 1 <;> cases h2:v 2 <;> simp [foldImp,TForm.evalBool,h0,h1,h2])
  simpa [ρ,TForm.eval,ImpValid] using h
end PeanisBridge.TracePropEntailment
