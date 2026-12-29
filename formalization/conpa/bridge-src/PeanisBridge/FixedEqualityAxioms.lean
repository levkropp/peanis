import PeanisBridge.FixedEqualityData
import PeanisBridge.FixedOrderAxioms

namespace PeanisBridge.FixedEqualityAxioms
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.InverseSyntax PeanisBridge.FixedEqualityData PeanisBridge.FixedAxiomTrace PeanisBridge.TraceModelRelation
open Peanis.Self (codeM codeF codeD)
open Language
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem eq_refl_sigma : sigmaSentence (Theory.Eq.refl ℒₒᵣ) = eq_refl_form := by decide +kernel

theorem eq_symm_sigma : sigmaSentence (Theory.Eq.symm ℒₒᵣ) = eq_symm_form := by decide +kernel

theorem eq_trans_sigma : sigmaSentence (Theory.Eq.trans ℒₒᵣ) = eq_trans_form := by decide +kernel

theorem eq_func_zero_sigma : sigmaSentence (Theory.Eq.funcExt ORing.Func.zero) = eq_func_zero_form := by decide +kernel

theorem eq_func_one_sigma : sigmaSentence (Theory.Eq.funcExt ORing.Func.one) = eq_func_one_form := by decide +kernel

theorem eq_func_add_sigma : sigmaSentence (Theory.Eq.funcExt ORing.Func.add) = eq_func_add_form := by decide +kernel

theorem eq_func_mul_sigma : sigmaSentence (Theory.Eq.funcExt ORing.Func.mul) = eq_func_mul_form := by decide +kernel

theorem eq_rel_eq_sigma : sigmaSentence (Theory.Eq.relExt ORing.Rel.eq) = eq_rel_eq_form := by decide +kernel

theorem eq_rel_lt_sigma : sigmaSentence (Theory.Eq.relExt ORing.Rel.lt) = eq_rel_lt_form := by decide +kernel

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

theorem eq_refl_native : ∃ a b k : V, traceRel (codeM (A:=Nat) .pa : V)
    (codeF (A:=Nat) (sigmaSentence (Theory.Eq.refl ℒₒᵣ)) : V) (codeD (A:=Nat) eq_refl_proof : V) a b k := by
  rw [eq_refl_sigma]
  exact fixedAccepted eq_refl_accepted

theorem eq_symm_native : ∃ a b k : V, traceRel (codeM (A:=Nat) .pa : V)
    (codeF (A:=Nat) (sigmaSentence (Theory.Eq.symm ℒₒᵣ)) : V) (codeD (A:=Nat) eq_symm_proof : V) a b k := by
  rw [eq_symm_sigma]
  exact fixedAccepted eq_symm_accepted

theorem eq_trans_native : ∃ a b k : V, traceRel (codeM (A:=Nat) .pa : V)
    (codeF (A:=Nat) (sigmaSentence (Theory.Eq.trans ℒₒᵣ)) : V) (codeD (A:=Nat) eq_trans_proof : V) a b k := by
  rw [eq_trans_sigma]
  exact fixedAccepted eq_trans_accepted

theorem eq_func_zero_native : ∃ a b k : V, traceRel (codeM (A:=Nat) .pa : V)
    (codeF (A:=Nat) (sigmaSentence (Theory.Eq.funcExt ORing.Func.zero)) : V) (codeD (A:=Nat) eq_func_zero_proof : V) a b k := by
  rw [eq_func_zero_sigma]
  exact fixedAccepted eq_func_zero_accepted

theorem eq_func_one_native : ∃ a b k : V, traceRel (codeM (A:=Nat) .pa : V)
    (codeF (A:=Nat) (sigmaSentence (Theory.Eq.funcExt ORing.Func.one)) : V) (codeD (A:=Nat) eq_func_one_proof : V) a b k := by
  rw [eq_func_one_sigma]
  exact fixedAccepted eq_func_one_accepted

theorem eq_func_add_native : ∃ a b k : V, traceRel (codeM (A:=Nat) .pa : V)
    (codeF (A:=Nat) (sigmaSentence (Theory.Eq.funcExt ORing.Func.add)) : V) (codeD (A:=Nat) eq_func_add_proof : V) a b k := by
  rw [eq_func_add_sigma]
  exact fixedAccepted eq_func_add_accepted

theorem eq_func_mul_native : ∃ a b k : V, traceRel (codeM (A:=Nat) .pa : V)
    (codeF (A:=Nat) (sigmaSentence (Theory.Eq.funcExt ORing.Func.mul)) : V) (codeD (A:=Nat) eq_func_mul_proof : V) a b k := by
  rw [eq_func_mul_sigma]
  exact fixedAccepted eq_func_mul_accepted

theorem eq_rel_eq_native : ∃ a b k : V, traceRel (codeM (A:=Nat) .pa : V)
    (codeF (A:=Nat) (sigmaSentence (Theory.Eq.relExt ORing.Rel.eq)) : V) (codeD (A:=Nat) eq_rel_eq_proof : V) a b k := by
  rw [eq_rel_eq_sigma]
  exact fixedAccepted eq_rel_eq_accepted

theorem eq_rel_lt_native : ∃ a b k : V, traceRel (codeM (A:=Nat) .pa : V)
    (codeF (A:=Nat) (sigmaSentence (Theory.Eq.relExt ORing.Rel.lt)) : V) (codeD (A:=Nat) eq_rel_lt_proof : V) a b k := by
  rw [eq_rel_lt_sigma]
  exact fixedAccepted eq_rel_lt_accepted


/-- Every equality axiom of the actual arithmetic language, including every
    available function and relation constructor, has a checked Peanis
    inverse sentence and a numerical trace in an arbitrary PA-minus model. -/
theorem fixedEqAxiomNative {σ : ArithmeticSentence} (h : σ ∈ (𝗘𝗤 ℒₒᵣ : ArithmeticTheory)) :
    ∃ d a b k : V, traceRel (codeM (A:=Nat) .pa : V)
      (codeF (A:=Nat) (sigmaSentence σ) : V) d a b k := by
  change Theory.IsEqAxiom ℒₒᵣ σ at h
  cases h with
  | refl => exact ⟨(codeD (A:=Nat) eq_refl_proof : V), eq_refl_native⟩
  | symm => exact ⟨(codeD (A:=Nat) eq_symm_proof : V), eq_symm_native⟩
  | trans => exact ⟨(codeD (A:=Nat) eq_trans_proof : V), eq_trans_native⟩
  | funcExt f =>
    cases f with
    | zero => exact ⟨(codeD (A:=Nat) eq_func_zero_proof : V), eq_func_zero_native⟩
    | one => exact ⟨(codeD (A:=Nat) eq_func_one_proof : V), eq_func_one_native⟩
    | add => exact ⟨(codeD (A:=Nat) eq_func_add_proof : V), eq_func_add_native⟩
    | mul => exact ⟨(codeD (A:=Nat) eq_func_mul_proof : V), eq_func_mul_native⟩
  | relExt r =>
    cases r with
    | eq => exact ⟨(codeD (A:=Nat) eq_rel_eq_proof : V), eq_rel_eq_native⟩
    | lt => exact ⟨(codeD (A:=Nat) eq_rel_lt_proof : V), eq_rel_lt_native⟩

theorem addZero_sigma : sigmaSentence PeanoMinus.Axiom.addZero = addZeroForm := by decide +kernel

open PeanisBridge.FixedSemiringData PeanisBridge.FixedSemiringAxioms
open PeanisBridge.FixedOrderData PeanisBridge.FixedOrderAxioms

/-- Exhaustive finite PA-minus axiom branch of the canonical Foundation
    root splitter. This still uses an external standard syntax argument;
    nonstandard induction instances and derivation-code simulation are separate. -/
theorem fixedPAminusNative {σ : ArithmeticSentence} (h : σ ∈ 𝗣𝗔⁻) :
    ∃ d a b k : V, traceRel (codeM (A:=Nat) .pa : V)
      (codeF (A:=Nat) (sigmaSentence σ) : V) d a b k := by
  change IsPeanoMinusAxiom σ at h
  cases h with
  | equal φ h => exact fixedEqAxiomNative h
  | addZero =>
    rw [addZero_sigma]
    exact ⟨(codeD (A:=Nat) addZeroProof : V),addZero_native_trace⟩
  | addAssoc => exact ⟨(codeD (A:=Nat) add_assoc_proof : V), add_assoc_native⟩
  | addComm => exact ⟨(codeD (A:=Nat) add_comm_proof : V), add_comm_native⟩
  | addEqOfLt => exact ⟨(codeD (A:=Nat) add_eq_of_lt_proof : V), add_eq_of_lt_native⟩
  | zeroLe => exact ⟨(codeD (A:=Nat) zero_le_proof : V), zero_le_native⟩
  | zeroLtOne => exact ⟨(codeD (A:=Nat) zero_lt_one_proof : V), zero_lt_one_native⟩
  | oneLeOfZeroLt => exact ⟨(codeD (A:=Nat) one_le_of_zero_lt_proof : V), one_le_of_zero_lt_native⟩
  | addLtAdd => exact ⟨(codeD (A:=Nat) add_lt_add_proof : V), add_lt_add_native⟩
  | mulZero => exact ⟨(codeD (A:=Nat) mul_zero_proof : V), mul_zero_native⟩
  | mulOne => exact ⟨(codeD (A:=Nat) mul_one_proof : V), mul_one_native⟩
  | mulAssoc => exact ⟨(codeD (A:=Nat) mul_assoc_proof : V), mul_assoc_native⟩
  | mulComm => exact ⟨(codeD (A:=Nat) mul_comm_proof : V), mul_comm_native⟩
  | mulLtMul => exact ⟨(codeD (A:=Nat) mul_lt_mul_proof : V), mul_lt_mul_native⟩
  | distr => exact ⟨(codeD (A:=Nat) mul_add_proof : V), mul_add_native⟩
  | ltIrrefl => exact ⟨(codeD (A:=Nat) lt_irrefl_proof : V), lt_irrefl_native⟩
  | ltTrans => exact ⟨(codeD (A:=Nat) lt_trans_proof : V), lt_trans_native⟩
  | ltTri => exact ⟨(codeD (A:=Nat) lt_tri_proof : V), lt_tri_native⟩

end PeanisBridge.FixedEqualityAxioms
