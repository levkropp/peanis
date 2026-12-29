import PeanisBridge.FixedSemiringData
import PeanisBridge.InverseSyntax
import PeanisBridge.TraceModelRelation
import PeanisBridge.FixedAxiomTrace

namespace PeanisBridge.FixedSemiringAxioms
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.InverseSyntax PeanisBridge.FixedSemiringData PeanisBridge.FixedAxiomTrace PeanisBridge.TraceModelRelation
open Peanis.Self (codeM codeF codeD)
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem add_assoc_sigma : sigmaSentence PeanoMinus.Axiom.addAssoc = add_assoc_form := by decide +kernel
theorem add_comm_sigma : sigmaSentence PeanoMinus.Axiom.addComm = add_comm_form := by decide +kernel
theorem mul_zero_sigma : sigmaSentence PeanoMinus.Axiom.mulZero = mul_zero_form := by decide +kernel
theorem mul_one_sigma : sigmaSentence PeanoMinus.Axiom.mulOne = mul_one_form := by decide +kernel
theorem mul_assoc_sigma : sigmaSentence PeanoMinus.Axiom.mulAssoc = mul_assoc_form := by decide +kernel
theorem mul_comm_sigma : sigmaSentence PeanoMinus.Axiom.mulComm = mul_comm_form := by decide +kernel
theorem mul_add_sigma : sigmaSentence PeanoMinus.Axiom.distr = mul_add_form := by decide +kernel

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

theorem add_assoc_native : ∃ a b k : V, PeanisBridge.TraceModelRelation.traceRel (codeM (A:=Nat) .pa : V)
    (codeF (A:=Nat) (sigmaSentence PeanoMinus.Axiom.addAssoc) : V) (codeD (A:=Nat) add_assoc_proof : V) a b k := by
  rw [add_assoc_sigma]
  exact fixedAccepted add_assoc_accepted

theorem add_comm_native : ∃ a b k : V, PeanisBridge.TraceModelRelation.traceRel (codeM (A:=Nat) .pa : V)
    (codeF (A:=Nat) (sigmaSentence PeanoMinus.Axiom.addComm) : V) (codeD (A:=Nat) add_comm_proof : V) a b k := by
  rw [add_comm_sigma]
  exact fixedAccepted add_comm_accepted

theorem mul_zero_native : ∃ a b k : V, PeanisBridge.TraceModelRelation.traceRel (codeM (A:=Nat) .pa : V)
    (codeF (A:=Nat) (sigmaSentence PeanoMinus.Axiom.mulZero) : V) (codeD (A:=Nat) mul_zero_proof : V) a b k := by
  rw [mul_zero_sigma]
  exact fixedAccepted mul_zero_accepted

theorem mul_one_native : ∃ a b k : V, PeanisBridge.TraceModelRelation.traceRel (codeM (A:=Nat) .pa : V)
    (codeF (A:=Nat) (sigmaSentence PeanoMinus.Axiom.mulOne) : V) (codeD (A:=Nat) mul_one_proof : V) a b k := by
  rw [mul_one_sigma]
  exact fixedAccepted mul_one_accepted

theorem mul_assoc_native : ∃ a b k : V, PeanisBridge.TraceModelRelation.traceRel (codeM (A:=Nat) .pa : V)
    (codeF (A:=Nat) (sigmaSentence PeanoMinus.Axiom.mulAssoc) : V) (codeD (A:=Nat) mul_assoc_proof : V) a b k := by
  rw [mul_assoc_sigma]
  exact fixedAccepted mul_assoc_accepted

theorem mul_comm_native : ∃ a b k : V, PeanisBridge.TraceModelRelation.traceRel (codeM (A:=Nat) .pa : V)
    (codeF (A:=Nat) (sigmaSentence PeanoMinus.Axiom.mulComm) : V) (codeD (A:=Nat) mul_comm_proof : V) a b k := by
  rw [mul_comm_sigma]
  exact fixedAccepted mul_comm_accepted

theorem mul_add_native : ∃ a b k : V, PeanisBridge.TraceModelRelation.traceRel (codeM (A:=Nat) .pa : V)
    (codeF (A:=Nat) (sigmaSentence PeanoMinus.Axiom.distr) : V) (codeD (A:=Nat) mul_add_proof : V) a b k := by
  rw [mul_add_sigma]
  exact fixedAccepted mul_add_accepted

end PeanisBridge.FixedSemiringAxioms
