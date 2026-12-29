import PeanisBridge.TraceIdentityFormula

namespace PeanisBridge.TraceClosureCode
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceFormulaScope PeanisBridge.TraceIdentityFormula PeanisBridge.TraceModelRelation PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem freeVarsClosure {p : V} (hp : IsUFormula ℒₒᵣ p) (k : V) :
    freeVariables ℒₒᵣ (qqAlls p k) = freeVariables ℒₒᵣ p := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ k ih =>
    rw [qqAlls_succ,freeVariables_all (isUFormula_qqAlls.mpr hp),ih]

theorem closedBodyIdentity {p : V} (hp : IsUFormula ℒₒᵣ p)
    (hc : (ℒₒᵣ).IsSentence (qqAlls p (bv ℒₒᵣ p))) :
    sigmaFormulaCode (bv ℒₒᵣ p) p =
    sigmaFormulaCode 0 (subst ℒₒᵣ (fvarVec (bv ℒₒᵣ p)) p) := by
  have hs : IsSemiformula ℒₒᵣ (bv ℒₒᵣ p) p := isSemiformula_iff.mpr ⟨hp,le_refl _⟩
  apply fvarFormulaIdentity hs
  have he := hc.freeVariables_eq
  rw [freeVarsClosure hp] at he
  intro x hx hm
  rw [he] at hm
  simp at hm

def allBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “y s. y=s”
  succ := .mkSigma “y z i s. y=(4+z)*(4+z)+4”

noncomputable def allConstruction : PR.Construction V allBlueprint where
  zero v := v 0
  succ _ _ z := forkV 4 z
  zero_defined := .mk fun v=>by simp [allBlueprint]
  succ_defined := .mk fun v=>by simp [allBlueprint,forkV]

noncomputable def iterAll (s k : V) : V := allConstruction.result ![s] k
noncomputable def iterAllGraph : 𝚺ᴬ₁.Semisentence 3 := allBlueprint.resultDef.rew (Rew.subst ![#0,#2,#1])
instance iterAll.defined : 𝚺ᴬ₁-Function₂ (iterAll : V→V→V) via iterAllGraph := .mk fun v=>by
  simp [iterAllGraph,iterAll,allConstruction.result_defined_iff,Matrix.constant_eq_singleton]
instance iterAll.definable : 𝚺ᴬ₁-Function₂ (iterAll : V→V→V) := iterAll.defined.to_definable
@[simp] theorem iterAll_zero (s : V) : iterAll s 0=s := by simp [iterAll,allConstruction]
@[simp] theorem iterAll_succ (s k : V) : iterAll s (k+1)=forkV 4 (iterAll s k) := by simp [iterAll,allConstruction]

theorem closureCodeAll {p N : V} (hp : IsUFormula ℒₒᵣ p) (k : V) :
    ∀ n≤N, n+k=N → sigmaFormulaCode n (qqAlls p k) = iterAll (sigmaFormulaCode N p) k := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero =>
    intro n hn e
    have he : n=N := by simpa using e
    subst n
    simp
  | succ k ih =>
    intro n hn e
    have e' : n+1+k=N := by rw [show n+1+k=n+(k+1) by ac_rfl,e]
    have hn' : n+1≤N := by rw [←e']; exact le_self_add
    rw [qqAlls_succ,sigmaFormulaCode_all _ (isUFormula_qqAlls.mpr hp),iterAll_succ,ih (n+1) hn' e']
    rfl

theorem closedBodyClosureCode {p : V} (hp : IsUFormula ℒₒᵣ p) :
    sigmaFormulaCode 0 (qqAlls p (bv ℒₒᵣ p)) =
      iterAll (sigmaFormulaCode (bv ℒₒᵣ p) p) (bv ℒₒᵣ p) :=
  closureCodeAll hp _ 0 (by simp) (by simp)

end PeanisBridge.TraceClosureCode
