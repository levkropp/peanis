import Peanis.Self.FirstOrderArbitraryModel

namespace Peanis.Self.FirstOrderModel

theorem mapOrigin {Γ : List Form} {a : Form} {f : Form→Form}
    (h : a∈Γ.map f) : ∃ b∈Γ, f b=a := by
  induction Γ with
  | nil => exact nomatch h
  | cons x xs ih =>
    change a∈f x::xs.map f at h
    cases h with
    | head => exact ⟨x,.head _,rfl⟩
    | tail _ ht =>
      obtain ⟨b,hb,eq⟩ := ih ht
      exact ⟨b,.tail _ hb,eq⟩

/-- Preservation for the actual Peanis .pa derivation relation in any
    first-order model satisfying the precise arithmetic axioms and induction
    schema. Classical stability is an explicit host premise, not an axiom
    hidden in the proof. -/
theorem derives_valid {V : Type} (o : Ops V) (model : PAFOModel o)
    (dne : ∀ P : Prop, (¬¬P)→P) {Γ : List Form} {p : Form}
    (h : Derives .pa Γ p) (ρ : Nat→V) (ctx : ∀q∈Γ, truth o ρ q) :
    truth o ρ p := by
  induction h generalizing ρ with
  | hyp h => exact ctx _ h
  | law l => exact law_valid o model ρ l
  | intro _ _ ih =>
    intro ha
    apply ih
    intro q hq
    cases hq with
    | head => exact ha
    | tail _ mem => exact ctx _ mem
  | app _ _ _ ih ik => exact ih ρ ctx (ik ρ ctx)
  | dne _ ih => exact dne _ (ih ρ ctx)
  | genN _ ih =>
    intro x
    apply ih
    intro q hq
    obtain ⟨a,ha,rfl⟩ := mapOrigin hq
    exact (truth_upN o ρ x a).mpr (ctx _ ha)
  | genS impossible _ _ => cases impossible
  | specN t _ _ ih => exact (truth_atN o ρ t _).mpr (ih ρ ctx (termVal o ρ t))
  | specS i impossible _ _ => cases impossible
  | @subst Γ a b q _ _ _ ih ik =>
    have eq : termVal o ρ a=termVal o ρ b := ih ρ ctx
    apply (truth_atN o ρ b q).mpr
    rw [←eq]
    exact (truth_atN o ρ a q).mp (ik ρ ctx)
  | ind a fo _ => exact induction_valid o model ρ a fo
  | comp a impossible _ => cases impossible

theorem theorem_valid {V : Type} (o : Ops V) (model : PAFOModel o)
    (dne : ∀ P : Prop, (¬¬P)→P) {p : Form} (h : Derives .pa [] p)
    (ρ : Nat→V) : truth o ρ p :=
  derives_valid o model dne h ρ (fun _ h=>nomatch h)

end Peanis.Self.FirstOrderModel
