import PeanisBridge.Tau
import Foundation.FirstOrder.Arithmetic.Schemata

namespace PeanisBridge
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open Peanis.Self.FirstOrderModel
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

def modelOps (V : Type) [ORingStructure V] : Ops V :=
  ⟨0,fun x=>x+1,(·+·),(·*·)⟩

theorem structure_standard (V : Type) [ORingStructure V] :
    structureOf (modelOps V) 1 (·<·) = Arithmetic.standardModel V := rfl

theorem tau_induction_eval {V : Type} [ORingStructure V] (p : Peanis.Form)
    (ρ : Nat→V) (x : V) :
    Semiformula.Eval ![x] ρ (tauForm some 1 p) ↔
      truth (modelOps V) (Peanis.push x ρ) p := by
  let e : Fin 0→V := ![]
  have h := tauForm_eval (modelOps V) 1 (·<·) (fun _=>rfl)
    (ξ:=Nat) some (x :> e) ρ p
  rw [structure_standard,rhoOf_push] at h
  have hr : rhoOf (modelOps V) some e ρ=ρ := by
    funext i
    simp [rhoOf,e]
  rw [hr] at h
  exact h

/-- Every actual Foundation PA model has the precise Peanis equation
    and induction schema semantics. No standardness premise. -/
theorem foundationPA_model (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    PAFOModel (modelOps V) := by
  letI : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := ModelsTheory.of_add_left V 𝗣𝗔⁻ (InductionScheme ℒₒᵣ (fun _ ↦ True))
  letI : V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ (fun _ ↦ True) :=
    ModelsTheory.of_add_right V 𝗣𝗔⁻ (InductionScheme ℒₒᵣ (fun _ ↦ True))
  constructor
  · intro a b eq
    change a+1=b+1 at eq
    rcases Arithmetic.lt_tri a b with h|h|h
    · exact False.elim (Arithmetic.lt_irrefl _ (eq ▸ Arithmetic.add_lt_add a b 1 h))
    · exact h
    · exact False.elim (Arithmetic.lt_irrefl _ (eq.symm ▸ Arithmetic.add_lt_add b a 1 h))
  · intro a eq
    change a+1=0 at eq
    have h : a<a+1 := by
      have h' := Arithmetic.add_lt_add (0:V) 1 a Arithmetic.zero_lt_one
      simpa [Arithmetic.add_comm,Arithmetic.add_zero'] using h'
    rw [eq] at h
    exact not_lt_of_ge (Arithmetic.zero_le a) h
  · exact Arithmetic.add_zero'
  · intro a b
    exact (Arithmetic.add_assoc a b 1).symm
  · exact Arithmetic.mul_zero'
  · intro a b
    change a*(b+1)=a*b+a
    rw [Arithmetic.mul_add_distr,Arithmetic.mul_one]
  · intro p fo ρ base step
    apply InductionScheme.succ_induction (C:=fun _ ↦ True)
      (P:=fun x=>truth (modelOps V) (Peanis.push x ρ) p)
    · exact ⟨ρ,tauForm some 1 p,trivial,fun x=>(tau_induction_eval p ρ x).symm⟩
    · exact base
    · exact step

theorem translatedDerives_foundationPA {p : Peanis.Form}
    (h : Peanis.Derives .pa [] p) : 𝗣𝗔 ⊢ closedTau p := by
  classical
  have hEq : 𝗘𝗤 ℒₒᵣ ⪯ 𝗜𝚺₁ := inferInstance
  have hPA : 𝗜𝚺₁ ⪯ 𝗣𝗔 := inferInstance
  letI : 𝗘𝗤 ℒₒᵣ ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans hEq hPA
  apply Arithmetic.complete 𝗣𝗔 (closedTau p)
  intro V _ _
  have q := translatedDerives_valid (modelOps V) 1 (·<·) (fun _=>rfl)
    (foundationPA_model V) (fun _ h=>Classical.byContradiction h) h
  rw [structure_standard] at q
  exact q

end PeanisBridge
