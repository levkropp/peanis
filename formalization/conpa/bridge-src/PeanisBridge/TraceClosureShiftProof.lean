import PeanisBridge.TraceClosureShiftFold
namespace PeanisBridge.TraceClosureShiftProof
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceHasAtom PeanisBridge.TraceTermSyntax PeanisBridge.TraceTermSubRules PeanisBridge.TraceFormulaSubRules PeanisBridge.TraceNumSub PeanisBridge.TraceTermUp PeanisBridge.TraceLiftIteration PeanisBridge.TraceStepMapAgreement PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode PeanisBridge.TracePAFormula PeanisBridge.TracePropEntailment PeanisBridge.TraceSequentFold PeanisBridge.TraceFormulaScope PeanisBridge.TraceClosureCode PeanisBridge.TraceGenEmpty PeanisBridge.TraceProofAtoms PeanisBridge.TraceSpecProof PeanisBridge.TracePlusInduction
open PeanisBridge.TraceLogicalProof PeanisBridge.TraceStepEquality PeanisBridge.TraceClosureShiftNum PeanisBridge.TraceClosureShiftTerm PeanisBridge.TraceClosureShiftTermTrace PeanisBridge.TraceClosureShiftFormula PeanisBridge.TraceClosureShiftFormulaTrace PeanisBridge.TraceClosureShiftFold
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem iterAllForm {p : V} (hp : PAForm p) (k : V) : PAForm (iterAll p k) := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simpa using hp
  | succ k ih => rw [iterAll_succ]; exact paAll ih

/-- Wrap a real FSub derivation in the model's finite block of quantifiers.
The induction is over the model, and the bounded complement maintains the
exact substitution depth rather than implicitly traversing standard Nat. -/
theorem iterAllSub {t p q k : V} (ht : HasAtom 2 t)
    (h : FSub (iterS (forkV 2 t) k) p q) :
    FSub (forkV 2 t) (iterAll p k) (iterAll q k) := by
  suffices h' : ∀ n : V, ∀ i≤k, i+n=k →
      FSub (iterS (forkV 2 t) i) (iterAll p n) (iterAll q n) by
    simpa using h' k 0 (by simp) (by simp)
  intro n
  induction n using ISigma1.sigma1_succ_induction with
  | hP => unfold FSub SubF forkV; aesop (config := { terminal := true, maxRuleApplications := 300, maxRuleApplicationDepth := 100 }) (rule_sets := [Definability])
  | zero =>
    intro i hi e; have he : i=k := by simpa using e
    subst i; simpa using h
  | succ n ih =>
    intro i hi e
    have e' : i+1+n=k := by rw [show i+1+n=i+(n+1) by ac_rfl,e]
    have hi' : i+1≤k := by rw [←e']; exact le_self_add
    have hh := ih (i+1) hi' e'
    rw [iterS_succ] at hh
    rw [iterAll_succ,iterAll_succ]
    exact subAllTrace (iterSort (atSort ht) i) hh

/-- The fully closed certificate can be specialized once, with the exact
numerical Peanis checker accepting the new proof code. -/
theorem specializeFoldStep {s : V} (hs : IsFormulaSet ℒₒᵣ s) (m : V)
    (h : ProvableCode (iterAll (stageFold s (m+1) s) (m+1))) :
    ProvableCode (iterAll (stageFold s m s) m) := by
  let p := iterAll (stageFold s (m+1) s) m
  let q := iterAll (stageFold s m s) m
  let t := vCode (m+1)
  have hp : PAForm p := iterAllForm (stageFoldForm hs (m+1) s) m
  have hq : PAForm q := iterAllForm (stageFoldForm hs m s) m
  have ht : HasAtom 2 t := hasVar (m+1)
  have hf : FSub (forkV 2 t) p q :=
    iterAllSub ht (stageFoldTrace hs m s)
  obtain ⟨d,hd⟩ := h
  have hc : PAContextChecks 0 (forkV 4 p) d := by
    rw [iterAll_succ] at hd
    simpa only [p,PAContextChecks,PAEmptyChecks,show forkV (0:V) 0=0 by simp [forkV]] using hd.2.2
  have hnew := paSpec (emptyCtx (V:=V)) hp ht hd.2.1 hf hc
  refine ⟨proofSpec p t d,hq,specSort hp.1 ht hd.2.1,?_⟩
  simpa only [q,PAContextChecks,PAEmptyChecks,show forkV (0:V) 0=0 by simp [forkV]] using hnew

/-- Generalize the original proof at the uniform model-finite bound and
repeatedly specialize every outer variable at its one-place shifted index.
This is a real proof transformation, preserving PAEmptyValid throughout. -/
theorem shiftedFoldProvable {s : V} (hs : IsFormulaSet ℒₒᵣ s)
    (h : ProvableCode (sequentCode s)) : ProvableCode (stageFold s 0 s) := by
  obtain ⟨B,hB⟩ := sequentFreeBoundExists s
  obtain ⟨d,hd⟩ := h
  have hclosed : ProvableCode (iterAll (stageFold s B s) B) := by
    rw [stageFoldIdentity hs hB]
    exact ⟨iterGen d B,iterGenValid hd B⟩
  suffices h' : ∀ n : V, ∀ k≤B, k+n=B → ProvableCode (iterAll (stageFold s k s) k) by
    simpa using h' B 0 (by simp) (by simp)
  intro n
  induction n using ISigma1.sigma1_succ_induction with
  | hP => unfold ProvableCode; definability
  | zero =>
    intro k hk e; have he : k=B := by simpa using e
    subst k; exact hclosed
  | succ n ih =>
    intro k hk e
    have e' : k+1+n=B := by rw [show k+1+n=k+(n+1) by ac_rfl,e]
    have hk' : k+1≤B := by rw [←e']; exact le_self_add
    exact specializeFoldStep hs k (ih (k+1) hk' e')
end PeanisBridge.TraceClosureShiftProof

