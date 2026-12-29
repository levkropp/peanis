import PeanisBridge.FixedOrderData
import PeanisBridge.FixedSemiringAxioms

namespace PeanisBridge.FixedOrderAxioms
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.InverseSyntax PeanisBridge.FixedOrderData PeanisBridge.FixedAxiomTrace PeanisBridge.TraceModelRelation
open Peanis.Self (codeM codeF codeD)
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem add_eq_of_lt_sigma : sigmaSentence PeanoMinus.Axiom.addEqOfLt = add_eq_of_lt_form := by decide +kernel

theorem zero_le_sigma : sigmaSentence PeanoMinus.Axiom.zeroLe = zero_le_form := by decide +kernel

theorem zero_lt_one_sigma : sigmaSentence PeanoMinus.Axiom.zeroLtOne = zero_lt_one_form := by decide +kernel

theorem one_le_of_zero_lt_sigma : sigmaSentence PeanoMinus.Axiom.oneLeOfZeroLt = one_le_of_zero_lt_form := by decide +kernel

theorem add_lt_add_sigma : sigmaSentence PeanoMinus.Axiom.addLtAdd = add_lt_add_form := by decide +kernel

theorem mul_lt_mul_sigma : sigmaSentence PeanoMinus.Axiom.mulLtMul = mul_lt_mul_form := by decide +kernel

theorem lt_irrefl_sigma : sigmaSentence PeanoMinus.Axiom.ltIrrefl = lt_irrefl_form := by decide +kernel

theorem lt_trans_sigma : sigmaSentence PeanoMinus.Axiom.ltTrans = lt_trans_form := by decide +kernel

theorem lt_tri_sigma : sigmaSentence PeanoMinus.Axiom.ltTri = lt_tri_form := by decide +kernel

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

theorem add_eq_of_lt_native : ∃ a b k : V, traceRel (codeM (A:=Nat) .pa : V)
    (codeF (A:=Nat) (sigmaSentence PeanoMinus.Axiom.addEqOfLt) : V) (codeD (A:=Nat) add_eq_of_lt_proof : V) a b k := by
  rw [add_eq_of_lt_sigma]
  exact fixedAccepted add_eq_of_lt_accepted

theorem zero_le_native : ∃ a b k : V, traceRel (codeM (A:=Nat) .pa : V)
    (codeF (A:=Nat) (sigmaSentence PeanoMinus.Axiom.zeroLe) : V) (codeD (A:=Nat) zero_le_proof : V) a b k := by
  rw [zero_le_sigma]
  exact fixedAccepted zero_le_accepted

theorem zero_lt_one_native : ∃ a b k : V, traceRel (codeM (A:=Nat) .pa : V)
    (codeF (A:=Nat) (sigmaSentence PeanoMinus.Axiom.zeroLtOne) : V) (codeD (A:=Nat) zero_lt_one_proof : V) a b k := by
  rw [zero_lt_one_sigma]
  exact fixedAccepted zero_lt_one_accepted

theorem one_le_of_zero_lt_native : ∃ a b k : V, traceRel (codeM (A:=Nat) .pa : V)
    (codeF (A:=Nat) (sigmaSentence PeanoMinus.Axiom.oneLeOfZeroLt) : V) (codeD (A:=Nat) one_le_of_zero_lt_proof : V) a b k := by
  rw [one_le_of_zero_lt_sigma]
  exact fixedAccepted one_le_of_zero_lt_accepted

theorem add_lt_add_native : ∃ a b k : V, traceRel (codeM (A:=Nat) .pa : V)
    (codeF (A:=Nat) (sigmaSentence PeanoMinus.Axiom.addLtAdd) : V) (codeD (A:=Nat) add_lt_add_proof : V) a b k := by
  rw [add_lt_add_sigma]
  exact fixedAccepted add_lt_add_accepted

theorem mul_lt_mul_native : ∃ a b k : V, traceRel (codeM (A:=Nat) .pa : V)
    (codeF (A:=Nat) (sigmaSentence PeanoMinus.Axiom.mulLtMul) : V) (codeD (A:=Nat) mul_lt_mul_proof : V) a b k := by
  rw [mul_lt_mul_sigma]
  exact fixedAccepted mul_lt_mul_accepted

theorem lt_irrefl_native : ∃ a b k : V, traceRel (codeM (A:=Nat) .pa : V)
    (codeF (A:=Nat) (sigmaSentence PeanoMinus.Axiom.ltIrrefl) : V) (codeD (A:=Nat) lt_irrefl_proof : V) a b k := by
  rw [lt_irrefl_sigma]
  exact fixedAccepted lt_irrefl_accepted

theorem lt_trans_native : ∃ a b k : V, traceRel (codeM (A:=Nat) .pa : V)
    (codeF (A:=Nat) (sigmaSentence PeanoMinus.Axiom.ltTrans) : V) (codeD (A:=Nat) lt_trans_proof : V) a b k := by
  rw [lt_trans_sigma]
  exact fixedAccepted lt_trans_accepted

theorem lt_tri_native : ∃ a b k : V, traceRel (codeM (A:=Nat) .pa : V)
    (codeF (A:=Nat) (sigmaSentence PeanoMinus.Axiom.ltTri) : V) (codeD (A:=Nat) lt_tri_proof : V) a b k := by
  rw [lt_tri_sigma]
  exact fixedAccepted lt_tri_accepted

end PeanisBridge.FixedOrderAxioms
