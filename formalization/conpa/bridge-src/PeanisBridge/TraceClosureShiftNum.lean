import PeanisBridge.TraceSequentAll

namespace PeanisBridge.TraceClosureShiftNum
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceHasAtom PeanisBridge.TraceTermSyntax PeanisBridge.TraceTermSubRules PeanisBridge.TraceNumSub PeanisBridge.TraceTermUp PeanisBridge.TraceLiftIteration PeanisBridge.InverseTermCode PeanisBridge.TraceStepEquality PeanisBridge.TraceStepMapAgreement
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The actual numerical substitution used when removing an outer
universal binder from a fully closed certificate. -/
noncomputable def atShiftS (u k : V) : V := iterS (forkV 2 (vCode u)) k

theorem atShiftSort (u k : V) : HasAtom 7 (atShiftS u k) :=
  iterSort (atSort (hasVar u)) k

/-- Under k binders, specializing at the free variable u preserves the k
inner bound variables, substitutes the next with u+k, and lowers the
remaining indices by one. These are actual checker trace witnesses. -/
theorem atShiftNum (u k z : V) :
    (z<k → Num (atShiftS u k) z (vCode z)) ∧
    (z=k → Num (atShiftS u k) z (vCode (u+k))) ∧
    (k≤z → Num (atShiftS u k) (z+1) (vCode z)) := by
  let B := z+1
  suffices h : ∀ i<B, (i<k → Num (atShiftS u k) i (vCode i)) ∧
      (i=k → Num (atShiftS u k) i (vCode (u+k))) ∧
      (k≤i → Num (atShiftS u k) (i+1) (vCode i)) by exact h z (lt_add_one z)
  induction k using ISigma1.sigma1_succ_induction with
  | hP => unfold atShiftS vCode Num forkV; definability
  | zero =>
    intro i hi
    refine ⟨?_,?_,?_⟩
    · intro h; exact False.elim (not_lt_zero h)
    · intro h; subst i; simpa [atShiftS,vCode] using numAtZero (hasVar u)
    · intro _; simpa [atShiftS,vCode] using numAtSucc (hasVar u) i
  | succ k ih =>
    intro i hi
    have hsort := atShiftSort u k
    rcases zero_or_succ i with rfl | ⟨j,rfl⟩
    · refine ⟨?_,?_,?_⟩
      · intro _; simpa [atShiftS,vCode] using numLiftZero hsort
      · intro h; exact False.elim ((ne_of_lt (show (0:V)<k+1 by simp)) h)
      · intro h; exact False.elim ((not_lt_of_ge h) (show (0:V)<k+1 by simp))
    · have hj : j<B := lt_trans (lt_add_one j) hi
      refine ⟨?_,?_,?_⟩
      · intro h; have he : j<k := by simpa using h
        simpa [atShiftS,vCode] using liftVar hsort ((ih j hj).1 he)
      · intro h; have he : j=k := by simpa using h
        simpa [atShiftS,vCode,add_assoc] using liftVar hsort ((ih j hj).2.1 he)
      · intro h; have he : k≤j := by simpa using h
        simpa [atShiftS,vCode] using liftVar hsort ((ih j hj).2.2 he)

/-- The free-variable index at the stage with k still-bound variables. -/
noncomputable def closureIndex (k x : V) : V := if x<k then x else x+k+1

/-- Removing outer variable k preserves the lower-index variables and
restores the intended shifted index for already discharged variables. -/
theorem closureStageNum (n k x : V) :
    Num (atShiftS (k+1) (n+k)) (n+closureIndex (k+1) x) (vCode (n+closureIndex k x)) := by
  by_cases h : x<k
  · rw [closureIndex,ite_eq_left (lt_trans h (lt_add_one k)),closureIndex,ite_eq_left h]
    exact (atShiftNum (k+1) (n+k) (n+x)).1 (by simpa [add_comm] using add_lt_add_left h n)
  · by_cases e : x=k
    · subst x
      rw [closureIndex,ite_eq_left (lt_add_one k),closureIndex,ite_eq_right (by simp : ¬ k<k)]
      simpa [add_assoc,add_comm,add_left_comm] using (atShiftNum (k+1) (n+k) (n+k)).2.1 rfl
    · have hlt : k<x := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm e)
      have hge : k+1≤x := by simpa using hlt
      rw [closureIndex,ite_eq_right (not_lt_of_ge hge),closureIndex,ite_eq_right h]
      have he : n+(x+(k+1)+1)=(n+(x+k+1))+1 := by ac_rfl
      rw [he]
      exact (atShiftNum (k+1) (n+k) (n+(x+k+1))).2.2 (by
        calc n+k ≤ n+(x+k) := by
               have h' : k≤x+k := by rw [add_comm]; exact le_self_add
               simpa [add_comm] using add_le_add_left h' n
             _ ≤ n+(x+k+1) := by exact le_of_lt (by simpa [add_comm] using add_lt_add_left (lt_add_one (x+k)) n))

theorem closureBoundNum (n k z : V) (h : z<n) :
    Num (atShiftS (k+1) (n+k)) z (vCode z) :=
  (atShiftNum (k+1) (n+k) z).1 (lt_of_lt_of_le h (by simp))

end PeanisBridge.TraceClosureShiftNum

