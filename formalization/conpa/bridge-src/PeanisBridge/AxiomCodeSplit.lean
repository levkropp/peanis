import Foundation.FirstOrder.Incompleteness.Definability

namespace PeanisBridge.AxiomCodeSplit
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Exact hRoot input in the modern Foundation PA-proof induction,
    over arbitrary (including nonstandard) IΣ₁ models. -/
theorem witnessSplit {w p : V} (h : 𝗣𝗔.IsAxiomWitness w p) :
    p ∈ 𝗣𝗔⁻.axiomClass ∨ InductionR (fun _=>True) p :=
  Peano.mem_axiomClass_iff.mp (Theory.mem_axiomClass_iff.mpr ⟨w,h⟩)

theorem inductionWitnessSplit {w p : V} (h : 𝗣𝗔.IsAxiomWitness w p) :
    p ∈ 𝗣𝗔⁻.axiomClass ∨ ∃ b K, p = Bootstrapping.qqAlls b (Bootstrapping.bv ℒₒᵣ b) ∧
      Bootstrapping.IsUFormula ℒₒᵣ b ∧ Bootstrapping.IsSemiformula ℒₒᵣ 1 K ∧
      Bootstrapping.subst ℒₒᵣ (Bootstrapping.fvarVec (Bootstrapping.bv ℒₒᵣ b)) b = indBodyVal K := by
  rcases witnessSplit h with h|⟨b,K,hp,hb,hK,_,hsub⟩
  · exact .inl h
  · exact .inr ⟨b,K,hp,hb,hK,hsub⟩

/-- For the canonical singleton presentation the model axiom code is
    exactly the cast of the actual quoted fixed source sentence. -/
theorem singletonAxiomCode (σ : ArithmeticSentence) (p : V) :
    p ∈ ({σ} : ArithmeticTheory).axiomClass ↔ p = (⌜σ⌝ : V) := by
  let φ : ℬ[<, ℒₒᵣ].Semiformula Empty 1 := ⟨“x. x = ↑(Encodable.encode σ)”, (Bounding.Hierarchy.zero_iff_bounded (Γ:=𝚺)).mp (by simp)⟩
  change (Semiformula.Eval ![p] Empty.elim) (Bounding.Prenex.ofΔ₀ φ 𝚺 1).val ↔ _
  rw [Bounding.Prenex.models_ofΔ₀]
  simp [φ,Sentence.quote_eq_encode]


theorem listAxiomCode (l : List ArithmeticSentence) (p : V) :
    letI := Theory.Presentation.ofList l
    p ∈ Theory.axiomClass ({φ | φ ∈ l} : ArithmeticTheory) ↔ ∃ σ ∈ l, p = (⌜σ⌝ : V) := by
  induction l with
  | nil =>
    change p ∈ Theory.axiomClass (∅ : ArithmeticTheory) ↔ _
    simp
  | cons σ l ih =>
    letI := Theory.Presentation.ofList l
    have h := Theory.mem_axiomClass_union (T:=({σ}:ArithmeticTheory)) (U:=({φ | φ∈l}:ArithmeticTheory)) (p:=p)
    change p ∈ Theory.axiomClass (({σ}:ArithmeticTheory) ∪ ({φ | φ∈l}:ArithmeticTheory)) ↔ _
    rw [h,singletonAxiomCode,ih]
    simp only [List.mem_cons]
    constructor
    · rintro (he|⟨ψ,hψ,he⟩)
      · exact ⟨σ,.inl rfl,he⟩
      · exact ⟨ψ,.inr hψ,he⟩
    · rintro ⟨ψ,(rfl|hm),he⟩
      · exact .inl he
      · exact .inr ⟨ψ,hm,he⟩

theorem finitePAminusAxiomCode (p : V) : p ∈ 𝗣𝗔⁻.axiomClass ↔ ∃ σ ∈ 𝗣𝗔⁻, p = (⌜σ⌝ : V) := by
  have h := listAxiomCode (V:=V) PeanoMinus.finite.toFinset.toList p
  change p ∈ 𝗣𝗔⁻.axiomClass ↔ _
  exact h.trans (by simp)

theorem rootCodeSplit {w p : V} (h : 𝗣𝗔.IsAxiomWitness w p) :
    (∃ σ ∈ 𝗣𝗔⁻, p = (⌜σ⌝ : V)) ∨ InductionR (fun _=>True) p :=
  (witnessSplit h).imp (finitePAminusAxiomCode p).mp id

end PeanisBridge.AxiomCodeSplit
