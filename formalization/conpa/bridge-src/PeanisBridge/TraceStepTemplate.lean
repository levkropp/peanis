import PeanisBridge.TraceStepEquality
import PeanisBridge.TraceBaseMaps
namespace PeanisBridge.TraceStepTemplate
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceTermUp
open PeanisBridge.TraceHasAtom PeanisBridge.TracePAFormula PeanisBridge.TraceTermSyntax PeanisBridge.TraceTermSubRules PeanisBridge.TraceFormulaSubRules PeanisBridge.TraceNumSub PeanisBridge.TraceBoundedTermMap PeanisBridge.TraceFormulaScope PeanisBridge.TraceFormulaSubstitution
open PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode PeanisBridge.TraceStepEquality
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def foundationPlus : V := (^#(0:V)) ^+ 𝟏

theorem plusTerm : IsSemiterm ℒₒᵣ 1 (foundationPlus : V) := by
  unfold foundationPlus; rw [Arithmetic.qqAdd,IsSemiterm.func]; simp [Arithmetic.qqOne_eq_qqFunc]

theorem plusTermCode : sigmaTermCode 1 (foundationPlus : V) = addTerm (vCode 0) oneCode := by
  unfold foundationPlus
  have hb : IsSemiterm ℒₒᵣ 1 (^#(0:V)) := IsSemiterm.bvar.mpr (by simp)
  have h₀ : IsUTerm ℒₒᵣ (^#(0:V)) := hb.isUTerm
  have h₁ : IsUTerm ℒₒᵣ (𝟏:V) := by rw [Arithmetic.qqOne_eq_qqFunc]; simp
  rw [sigmaTermCode_add h₀ h₁, sigmaTermCode_bvar,sigmaTermCode_one]
  rfl

theorem templateBoundedMap (F : V) : BoundedTermMap (forkV 5 0) 1 2 ?[(^#(0:V))] F := by
  refine ⟨liftSort upSort,IsSemitermVec.singleton.mpr (IsSemiterm.bvar.mpr (by simp)),?_,?_⟩
  · intro z hz; have he : z=0 := lt_one_iff_eq_zero.mp hz
    subst z
    simp only [nth_adjoin_zero,sigmaTermCode_bvar]
    exact numLiftZero upSort
  · intro x hx
    have h := numLiftSucc (V:=V) upSort (hasVar (x+1)) (hasVar (x+1+1)) (numUp x) (subUpVar (x+1))
    have h1 : 1+x=x+1 := by ac_rfl
    have h2 : 2+x=x+1+1 := by rw [←one_add_one_eq_two]; ac_rfl
    rwa [h1,h2]

theorem plusTemplateMap (F : V) : BoundedTermMap (forkV 2 (addTerm (vCode 0) oneCode)) 2 1 ?[(foundationPlus : V), (^#(0:V))] F := by
  have ht : HasAtom (2:V) (addTerm (vCode 0) oneCode) := hasAdd (hasVar 0) (hasSucc hasZero)
  refine ⟨atSort ht,IsSemitermVec.doubleton.mpr ⟨plusTerm,IsSemiterm.bvar.mpr (by simp)⟩,?_,?_⟩
  · intro z hz
    have he : z=0 ∨ z=1 := by
      rcases zero_or_succ z with rfl | ⟨i,rfl⟩
      · exact Or.inl rfl
      · right; have hi : i<1 := by simpa [←one_add_one_eq_two] using hz
        simp [lt_one_iff_eq_zero.mp hi]
    rcases he with rfl | rfl
    · simp [plusTermCode]; exact numAtZero ht
    · simp [sigmaTermCode_bvar]; simpa using numAtSucc ht 0
  · intro x hx
    have h := numAtSucc ht (1+x)
    have h1 : 2+x=1+x+1 := by rw [←one_add_one_eq_two]; ac_rfl
    rwa [h1]

noncomputable def template (p : V) : V := subst ℒₒᵣ ?[(^#(0:V))] p

theorem templateSort {p : V} (hp : IsSemiformula ℒₒᵣ 1 p) : IsSemiformula ℒₒᵣ 2 (template p) :=
  hp.subst (templateBoundedMap 0).2.1

theorem templateTrace {p F : V} (hp : IsSemiformula ℒₒᵣ 1 p) (hb : FormulaFreeBound F p) :
    FSub (forkV 5 0) (sigmaFormulaCode 1 p) (sigmaFormulaCode 2 (template p)) :=
  formulaSubstitutionTrace (templateBoundedMap F) hp hb

theorem plusTemplateExact {p : V} (hp : IsSemiformula ℒₒᵣ 1 p) :
    subst ℒₒᵣ ?[(foundationPlus : V), (^#(0:V))] (template p) = subst ℒₒᵣ ?[(foundationPlus : V)] p := by
  unfold template
  rw [substs_substs hp (plusTemplateMap 0).2.1 (templateBoundedMap 0).2.1]
  simp [termSubstVec_cons₁]

theorem plusTemplateTrace {p F : V} (hp : IsSemiformula ℒₒᵣ 1 p) (hb : FormulaFreeBound F (template p)) :
    FSub (forkV 2 (addTerm (vCode 0) oneCode)) (sigmaFormulaCode 2 (template p))
      (sigmaFormulaCode 1 (subst ℒₒᵣ ?[(foundationPlus : V)] p)) := by
  have h := formulaSubstitutionTrace (plusTemplateMap F) (templateSort hp) hb
  rwa [plusTemplateExact hp] at h
end PeanisBridge.TraceStepTemplate
