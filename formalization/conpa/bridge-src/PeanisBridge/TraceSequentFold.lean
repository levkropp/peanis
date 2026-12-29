import PeanisBridge.TraceRootReadback
import Foundation.FirstOrder.Arithmetic.HFS.PRF
namespace PeanisBridge.TraceSequentFold
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TracePAFormula PeanisBridge.TracePropEntailment PeanisBridge.InverseFormulaCode
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def seqBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “y s. y=0”
  succ := .mkSigma “y z i s. (i ∈ s ∧ ∃ f, !sigmaFormulaCodeGraph f 0 i ∧ !orGraph y f z) ∨ (¬ i ∈ s ∧ y=z)”

noncomputable def seqConstruction : PR.Construction V seqBlueprint where
  zero _ := 0
  succ v i z := if i∈v 0 then orCode (sigmaFormulaCode 0 i) z else z
  zero_defined := .mk fun v=>by simp [seqBlueprint]
  succ_defined := .mk fun v=>by
    simp [seqBlueprint,sigmaFormulaCode.defined.df,orCode.defined.df]
    split_ifs <;> simp_all

noncomputable def seqAcc (s k : V) : V := seqConstruction.result ![s] k
noncomputable def seqAccGraph : 𝚺ᴬ₁.Semisentence 3 := seqBlueprint.resultDef.rew (Rew.subst ![#0,#2,#1])
instance seqAcc.defined : 𝚺ᴬ₁-Function₂ (seqAcc : V→V→V) via seqAccGraph := .mk fun v=>by
  simp [seqAccGraph,seqAcc,seqConstruction.result_defined_iff,Matrix.constant_eq_singleton]
instance seqAcc.definable : 𝚺ᴬ₁-Function₂ (seqAcc : V→V→V) := seqAcc.defined.to_definable
@[simp] theorem seqAcc_zero (s : V) : seqAcc s 0=0 := by simp [seqAcc,seqConstruction]
@[simp] theorem seqAcc_succ (s k : V) : seqAcc s (k+1) = if k∈s then orCode (sigmaFormulaCode 0 k) (seqAcc s k) else seqAcc s k := by simp [seqAcc,seqConstruction]

theorem seqAccForm {s : V} (hs : IsFormulaSet ℒₒᵣ s) (k : V) : PAForm (seqAcc s k) := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simpa using (paBot (V:=V))
  | succ k ih =>
    rw [seqAcc_succ]
    split_ifs with h
    · have hf : IsSemiformula ℒₒᵣ 0 k := hs k h
      exact paOr (paFormulaTrace 0 k hf.isUFormula) ih
    · exact ih

theorem seqAccStable (s k : V) (hsk : s≤k) (n : V) : seqAcc s (k+n)=seqAcc s k := by
  induction n using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ n ih =>
    rw [←add_assoc,seqAcc_succ]
    have h : ¬ k+n ∈ s := fun hm=>not_lt_of_ge (le_trans hsk le_self_add) (lt_of_mem hm)
    simp [h,ih]

noncomputable def sequentCode (s : V) : V := seqAcc s s

theorem sequentForm {s : V} (hs : IsFormulaSet ℒₒᵣ s) : PAForm (sequentCode s) := seqAccForm hs s

theorem seqAcc_empty (k : V) : seqAcc 0 k=0 := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ k ih => simp [ih]
end
end PeanisBridge.TraceSequentFold
