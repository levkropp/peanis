import PeanisBridge.TraceFormulaSubstitution

namespace PeanisBridge.TraceBaseMaps
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceHasAtom PeanisBridge.TraceTermSyntax PeanisBridge.TraceTermScope PeanisBridge.TraceNumSub PeanisBridge.TraceTermSubRules PeanisBridge.TraceFormulaSubRules
open PeanisBridge.TraceBoundedTermMap PeanisBridge.TraceFormulaScope PeanisBridge.TraceFormulaSubstitution
open PeanisBridge.TraceModelRelation PeanisBridge.TraceActualAtoms PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode
open Peanis.Self.FirstOrderTrace Peanis.Self.Symbolic
open Peanis.Self (Code Atom Clause)
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- A set-variable shift leaves every arithmetic number variable unchanged.
The literal sort and numerical traces use rules 38 and 68 of the original checker. -/
theorem upSSort : HasAtom (7:V) (forkV 1 0) := by
  have h := actualNullary (V:=V) 38 (r_isS p_upS) (by rfl)
  simpa [r_isS,p_upS,Peanis.Self.Atom.key,codeModel,forkV] using h

theorem numIdentityTrace (i : V) : Num (forkV 1 0) i (forkV 0 i) := by
  have h := actualUnary 68 (r_isN (.slot 0)) (r_num p_upS (.slot 0) (p_v (.slot 0))) i
    (by simpa [r_isN,Peanis.Self.Atom.key,codeModel,Peanis.push] using hasNumTrace i) (by rfl)
  simpa [Num,r_num,p_upS,p_v,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

/-- Specialization removes the one bound variable. This holds for arbitrary
internal closed-depth terms, including terms using free numerical parameters. -/
theorem atBoundedMap {t : V} (ht : IsSemiterm ℒₒᵣ 0 t) (F : V) :
    BoundedTermMap (forkV 2 (sigmaTermCode 0 t)) 1 0 ?[t] F := by
  have ha := hasTermTrace 0 t ht.isUTerm
  refine ⟨atSort ha,IsSemitermVec.singleton.mpr ht,?_,?_⟩
  · intro z hz
    have : z=0 := lt_one_iff_eq_zero.mp hz
    subst z
    simpa using numAtZero ha
  · intro x _
    rw [add_comm (1:V) x,zero_add]
    exact numAtSucc ha x

theorem specializeFormulaTrace {t p F : V} (ht : IsSemiterm ℒₒᵣ 0 t) (hp : IsSemiformula ℒₒᵣ 1 p)
    (hb : FormulaFreeBound F p) :
    FSub (forkV 2 (sigmaTermCode 0 t)) (sigmaFormulaCode 1 p) (sigmaFormulaCode 0 (subst ℒₒᵣ ?[t] p)) :=
  formulaSubstitutionTrace (atBoundedMap ht F) hp hb

/-- Reclassifying a closed body's bound variables as the matching free
variables is index identity in the Peanis first-order numerical syntax. -/
theorem fvarBoundedMap (n : V) :
    BoundedTermMap (forkV 1 0) n 0 (fvarVec n) 0 := by
  refine ⟨upSSort,IsSemitermVec.iff.mpr ⟨len_fvarVec n,?_⟩,?_,?_⟩
  · intro i hi
    rw [nth_fvarVec n i hi]
    exact IsSemiterm.fvar 0 i
  · intro i hi
    rw [nth_fvarVec n i hi,sigmaTermCode_fvar,zero_add]
    exact numIdentityTrace i
  · intro x hx
    have hn : ¬ x < 0 := by simp
    exact False.elim (hn hx)

theorem fvarFormulaTrace {n p : V} (hp : IsSemiformula ℒₒᵣ n p)
    (hb : FormulaFreeBound 0 p) :
    FSub (forkV 1 0) (sigmaFormulaCode n p) (sigmaFormulaCode 0 (subst ℒₒᵣ (fvarVec n) p)) :=
  formulaSubstitutionTrace (fvarBoundedMap n) hp hb

end PeanisBridge.TraceBaseMaps
