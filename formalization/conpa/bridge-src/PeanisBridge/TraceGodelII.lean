import PeanisBridge.TraceCanonicalDerivation
import PeanisBridge.PAModel
import Foundation.FirstOrder.Incompleteness.Second

namespace PeanisBridge.TraceGodelII
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.Entailment
open PeanisBridge.TraceCanonicalDerivation PeanisBridge.TraceModelRelation PeanisBridge.TraceProofSigma PeanisBridge.TraceConBounded PeanisBridge.InverseFormulaCode
open Peanis.Self.FirstOrderTrace Peanis.Self.FirstOrderTrace.Formula
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option linter.style.haveILetI false

section Internal
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Canonical Foundation PA's numerical proof of falsity yields a witness
of the literal first-order Peanis checker trace proving falsity. The
theorem holds in every IΣ1 model, not only in the standard naturals. -/
theorem canonicalBotTrace (h : Provable (𝗣𝗔) (⌜(⊥ : Sentence ℒₒᵣ)⌝ : V)) :
    ∃ d a b k : V, traceRel (Peanis.Self.codeM (A:=Nat) .pa : V)
      (Peanis.Self.codeF (A:=Nat) .bot : V) d a b k := by
  have hc : (ℒₒᵣ).IsSentence (^⊥:V) := by constructor <;> simp
  change Provable (𝗣𝗔) (^⊥:V) at h
  obtain ⟨d,a,b,k,ht⟩ := canonicalProvableTrace h hc
  exact ⟨d,a,b,k,by simpa [Peanis.Self.codeM,Peanis.Self.codeF,PeanisBridge.InverseTermCode.forkV] using ht⟩

/-- The Peanis first-order consistency formula implies canonical PA
consistency throughout the model class needed by Gödel II. -/
theorem boundedConCanonical (h : boundedCon.val.Evalb (![] : Fin 0→V)) :
    (𝗣𝗔 : ArithmeticTheory).Consistent V := by
  intro hbot
  apply (boundedCon_not_provableSigma.mp h)
  exact (provableSigma_native _ _).mpr (canonicalBotTrace hbot)

end Internal

/-- A proof in IΣ1 itself of the implication between the exact translated
Peanis consistency sentence and the canonical Foundation consistency
sentence; obtained from all-model completeness using the checked proof
predicate simulation above. -/
theorem weakBaseConsistencyImplication :
    𝗜𝚺₁ ⊢ (closedTau conPA 🡒 (𝗣𝗔 : ArithmeticTheory).consistent.val) := by
  apply Arithmetic.complete 𝗜𝚺₁ _
  intro V _ _
  have h : (closedTau conPA).Evalb (![] : Fin 0→V) →
      ((𝗣𝗔 : ArithmeticTheory).consistent.val).Evalb (![] : Fin 0→V) := fun hp =>
    (consistent.defined (𝗣𝗔 : ArithmeticTheory)).mpr (boundedConCanonical (boundedCon_tau.mpr hp))
  simpa using h

/-- Conditional Gödel II for the literal Peanis first-order consistency
formula. No claim of a PA proof of its own consistency is made. -/
theorem peanisConPAUnprovableWithConsistency [Entailment.Consistent (𝗣𝗔 : ArithmeticTheory)] :
    ¬Peanis.Derives .pa [] conPA := by
  intro h
  have hp := translatedDerives_foundationPA h
  have hi : 𝗣𝗔 ⊢ (closedTau conPA 🡒 (𝗣𝗔 : ArithmeticTheory).consistent.val) :=
    Entailment.WeakerThan.pbl (𝓢:=𝗜𝚺₁) (𝓣:=𝗣𝗔) weakBaseConsistencyImplication
  exact consistent_unprovable (𝗣𝗔 : ArithmeticTheory) (hi ⨀ hp)

/-- The stock Lean metatheory supplies ordinary PA consistency through
the standard natural-number model. The object conclusion remains
unprovability in Peanis PA, not an internal consistency proof. -/
theorem peanisConPAUnprovable : ¬Peanis.Derives .pa [] conPA := by
  letI : Entailment.Consistent (𝗣𝗔 : ArithmeticTheory) :=
    ArithmeticTheory.consistent_of_sound (𝗣𝗔 : ArithmeticTheory) (Eq ⊥) rfl
  exact peanisConPAUnprovableWithConsistency

end PeanisBridge.TraceGodelII

