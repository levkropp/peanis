import PeanisBridge.TraceBoundedTermMap
import Foundation.FirstOrder.Arithmetic.HFS.PRF

namespace PeanisBridge.TraceLiftIteration
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceBoundedTermMap PeanisBridge.InverseTermCode
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def liftSBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “y s. y=s”
  succ := .mkSigma “y z i s. y=(5+z)*(5+z)+5”

noncomputable def liftSConstruction : PR.Construction V liftSBlueprint where
  zero v := v 0
  succ _ _ z := forkV 5 z
  zero_defined := .mk fun v=>by simp [liftSBlueprint]
  succ_defined := .mk fun v=>by simp [liftSBlueprint,forkV]

noncomputable def liftWBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “y w. y=w”
  succ := (qVecGraph ℒₒᵣ).rew (Rew.subst ![#0,#1])

noncomputable def liftWConstruction : PR.Construction V liftWBlueprint where
  zero v := v 0
  succ _ _ z := qVec ℒₒᵣ z
  zero_defined := .mk fun v=>by simp [liftWBlueprint]
  succ_defined := .mk fun v=>by
    simp [liftWBlueprint,Matrix.comp_vecCons']

noncomputable def iterS (s k : V) : V := liftSConstruction.result ![s] k
noncomputable def iterW (w k : V) : V := liftWConstruction.result ![w] k
noncomputable def iterSGraph : 𝚺ᴬ₁.Semisentence 3 := liftSBlueprint.resultDef.rew (Rew.subst ![#0,#2,#1])
noncomputable def iterWGraph : 𝚺ᴬ₁.Semisentence 3 := liftWBlueprint.resultDef.rew (Rew.subst ![#0,#2,#1])
instance iterS.defined : 𝚺ᴬ₁-Function₂ (iterS : V→V→V) via iterSGraph := .mk fun v=>by
  simp [iterSGraph,iterS,liftSConstruction.result_defined_iff,Matrix.constant_eq_singleton]
instance iterW.defined : 𝚺ᴬ₁-Function₂ (iterW : V→V→V) via iterWGraph := .mk fun v=>by
  simp [iterWGraph,iterW,liftWConstruction.result_defined_iff,Matrix.constant_eq_singleton]
instance iterS.definable : 𝚺ᴬ₁-Function₂ (iterS : V→V→V) := iterS.defined.to_definable
instance iterW.definable : 𝚺ᴬ₁-Function₂ (iterW : V→V→V) := iterW.defined.to_definable
@[simp] theorem iterS_zero (s : V) : iterS s 0=s := by simp [iterS,liftSConstruction]
@[simp] theorem iterW_zero (w : V) : iterW w 0=w := by simp [iterW,liftWConstruction]
@[simp] theorem iterS_succ (s k : V) : iterS s (k+1)=forkV 5 (iterS s k) := by simp [iterS,liftSConstruction]
@[simp] theorem iterW_succ (w k : V) : iterW w (k+1)=qVec ℒₒᵣ (iterW w k) := by simp [iterW,liftWConstruction]

/-- Arbitrary internal binder depths have actual matched substitution vectors
    and Peanis lift substitutions, with a uniform finite free-variable bound.
    Foundation's primitive recursion construction is internal to IΣ₁. -/
theorem iterBoundedMap {s n m w F : V} (h : BoundedTermMap s n m w F) (k : V) :
    BoundedTermMap (iterS s k) (n+k) (m+k) (iterW w k) F := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simpa using h
  | succ k ih =>
    simpa [add_assoc] using liftBoundedTermMap ih
end PeanisBridge.TraceLiftIteration
