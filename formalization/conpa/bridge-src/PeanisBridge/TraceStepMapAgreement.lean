import PeanisBridge.TraceStepTemplate
namespace PeanisBridge.TraceStepMapAgreement
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceHasAtom PeanisBridge.TraceTermSyntax PeanisBridge.TraceTermSubRules PeanisBridge.TraceNumSub PeanisBridge.TraceTermUp PeanisBridge.TraceLiftIteration PeanisBridge.InverseTermCode PeanisBridge.TraceStepEquality
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def stepS (k : V) : V := iterS (forkV 4 0) k
noncomputable def templateS (k : V) : V := iterS (forkV 5 0) k
noncomputable def atSuccS (k : V) : V := iterS (forkV 2 (succTerm (vCode 0))) k

theorem iterSort {s : V} (hs : HasAtom 7 s) (k : V) : HasAtom 7 (iterS s k) := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simpa using hs
  | succ k ih => rw [iterS_succ]; exact liftSort ih

theorem liftVar {s i j : V} (hs : HasAtom 7 s) (hn : Num s i (vCode j)) : Num (forkV 5 s) (i+1) (vCode (j+1)) :=
  numLiftSucc hs (hasVar j) (hasVar (j+1)) hn (subUpVar j)

theorem liftSuccVar {s i j : V} (hs : HasAtom 7 s) (hn : Num s i (succTerm (vCode j))) : Num (forkV 5 s) (i+1) (succTerm (vCode (j+1))) :=
  numLiftSucc hs (hasSucc (hasVar j)) (hasSucc (hasVar (j+1))) hn (subSuccTrace upSort (hasVar j) (hasVar (j+1)) (subUpVar j))

theorem stepNum (k z : V) : (z=k → Num (stepS k) z (succTerm (vCode z))) ∧ (z≠k → Num (stepS k) z (vCode z)) := by
  let B := z+1
  suffices h : ∀ i<B, (i=k → Num (stepS k) i (succTerm (vCode i))) ∧ (i≠k → Num (stepS k) i (vCode i)) by exact h z (lt_add_one z)
  induction k using ISigma1.sigma1_succ_induction with
  | hP => unfold stepS succTerm vCode Num forkV; definability
  | zero =>
    intro i hi; constructor
    · intro h; subst i; simpa [stepS,succTerm,vCode] using (numStepZero (V:=V))
    · intro h; rcases zero_or_succ i with rfl | ⟨j,rfl⟩
      · exact False.elim (h rfl)
      · simpa [stepS,vCode] using numStepSucc j
  | succ k ih =>
    intro i hi
    have hsort := iterSort (V:=V) stepSort k
    rcases zero_or_succ i with rfl | ⟨j,rfl⟩
    · constructor
      · intro h; exact False.elim ((by simp : (0:V) ≠ k+1) h)
      · intro _; simpa [stepS,vCode] using numLiftZero hsort
    · have hj : j<B := lt_trans (lt_add_one j) hi
      constructor
      · intro h; have he : j=k := by simpa using h
        simpa [stepS] using liftSuccVar hsort ((ih j hj).1 he)
      · intro h; have he : j≠k := by intro e; exact h (by rw [e])
        simpa [stepS] using liftVar hsort ((ih j hj).2 he)

theorem templateNum (k z : V) : (z≤k → Num (templateS k) z (vCode z)) ∧ (k<z → Num (templateS k) z (vCode (z+1))) := by
  let B := z+1
  suffices h : ∀ i<B, (i≤k → Num (templateS k) i (vCode i)) ∧ (k<i → Num (templateS k) i (vCode (i+1))) by exact h z (lt_add_one z)
  induction k using ISigma1.sigma1_succ_induction with
  | hP => unfold templateS vCode Num forkV; definability
  | zero =>
    intro i hi; constructor
    · intro h
      have he : i=0 := by simpa using h
      subst i
      simpa [templateS,vCode] using (numLiftZero (V:=V) upSort)
    · intro h; rcases zero_or_succ i with rfl | ⟨j,rfl⟩
      · exact False.elim (not_lt_zero h)
      · simpa [templateS,vCode] using liftVar (V:=V) upSort (numUp j)
  | succ k ih =>
    intro i hi
    have hsort := iterSort (V:=V) (liftSort upSort) k
    rcases zero_or_succ i with rfl | ⟨j,rfl⟩
    · constructor
      · intro _; simpa [templateS,vCode] using numLiftZero hsort
      · intro hz; exact False.elim (not_lt_zero hz)
    · have hj : j<B := lt_trans (lt_add_one j) hi
      constructor
      · intro h; have he : j≤k := by simpa using h
        simpa [templateS] using liftVar hsort ((ih j hj).1 he)
      · intro h; have he : k<j := by simpa using h
        simpa [templateS] using liftVar hsort ((ih j hj).2 he)

theorem atSuccNum (k z : V) : (z<k → Num (atSuccS k) z (vCode z)) ∧
    (z=k → Num (atSuccS k) z (succTerm (vCode z))) ∧ (k≤z → Num (atSuccS k) (z+1) (vCode z)) := by
  let B := z+1
  suffices h : ∀ i<B, (i<k → Num (atSuccS k) i (vCode i)) ∧ (i=k → Num (atSuccS k) i (succTerm (vCode i))) ∧ (k≤i → Num (atSuccS k) (i+1) (vCode i)) by exact h z (lt_add_one z)
  induction k using ISigma1.sigma1_succ_induction with
  | hP => unfold atSuccS succTerm vCode Num forkV; definability
  | zero =>
    intro i hi
    have ht : HasAtom (2:V) (succTerm (vCode 0)) := hasSucc (hasVar 0)
    refine ⟨fun h=>False.elim (not_lt_zero h),?_,?_⟩
    · intro h; subst i; simpa [atSuccS] using numAtZero ht
    · intro _; simpa [atSuccS,vCode] using numAtSucc ht i
  | succ k ih =>
    intro i hi
    have hsort := iterSort (V:=V) (atSort (hasSucc (hasVar 0))) k
    rcases zero_or_succ i with rfl | ⟨j,rfl⟩
    · refine ⟨?_,?_,?_⟩
      · intro _; simpa [atSuccS,vCode,succTerm] using numLiftZero hsort
      · intro h; exact False.elim ((by simp : (0:V) ≠ k+1) h)
      · intro h; exact False.elim ((not_lt_of_ge h) (by simp : (0:V)<k+1))
    · have hj : j<B := lt_trans (lt_add_one j) hi
      refine ⟨?_,?_,?_⟩
      · intro h; have he : j<k := by simpa using h
        simpa [atSuccS,succTerm,vCode] using liftVar hsort ((ih j hj).1 he)
      · intro h; have he : j=k := by simpa using h
        simpa [atSuccS,succTerm,vCode] using liftSuccVar hsort ((ih j hj).2.1 he)
      · intro h; have he : k≤j := by simpa using h
        simpa [atSuccS,succTerm,vCode] using liftVar hsort ((ih j hj).2.2 he)
/-- The actual three lifted numeric substitutions commute on every internal
variable index, not only on standard values. The intermediate term is a
variable and the two resulting term codes are literally identical. -/
theorem stepTemplateNumAgreement (k z : V) : ∃ w y : V,
    Num (templateS k) z (vCode w) ∧ Num (atSuccS k) w y ∧ Num (stepS k) z y := by
  rcases lt_trichotomy z k with h | h | h
  · exact ⟨z,vCode z,(templateNum k z).1 (le_of_lt h),(atSuccNum k z).1 h,(stepNum k z).2 (ne_of_lt h)⟩
  · exact ⟨z,succTerm (vCode z),(templateNum k z).1 (le_of_eq h),(atSuccNum k z).2.1 h,(stepNum k z).1 h⟩
  · exact ⟨z+1,vCode z,(templateNum k z).2 h,(atSuccNum k z).2.2 (le_of_lt h),(stepNum k z).2 (ne_of_gt h)⟩
end PeanisBridge.TraceStepMapAgreement
