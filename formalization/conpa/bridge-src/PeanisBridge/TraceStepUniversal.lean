import PeanisBridge.TraceContextGen
namespace PeanisBridge.TraceStepUniversal
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceHasAtom PeanisBridge.TraceTermSyntax PeanisBridge.TraceTermSubRules PeanisBridge.TraceFormulaSubRules PeanisBridge.TraceNumSub PeanisBridge.TraceBoundedTermMap PeanisBridge.TraceFormulaScope PeanisBridge.TraceFormulaSubstitution PeanisBridge.TraceGenEmpty PeanisBridge.TraceLogicalProof PeanisBridge.TraceSpecProof PeanisBridge.TraceIndProof PeanisBridge.TracePAFormula PeanisBridge.TraceStepEquality PeanisBridge.TraceStepTemplate PeanisBridge.TraceStepFormulaAgreement PeanisBridge.TraceStepProofTransport PeanisBridge.TraceContextGen PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem freeBoundSelf (p : V) : FormulaFreeBound (freeVariables ℒₒᵣ p) p := by intro x hx _; exact hx

theorem varTemplateMap (F : V) : BoundedTermMap (forkV 2 (vCode 0)) 2 1 ?[(^#(0:V)), (^#(0:V))] F := by
  have ht : HasAtom (2:V) (vCode 0) := hasVar 0
  refine ⟨atSort ht,IsSemitermVec.doubleton.mpr ⟨IsSemiterm.bvar.mpr (by simp),IsSemiterm.bvar.mpr (by simp)⟩,?_,?_⟩
  · intro z hz
    have he : z=0 ∨ z=1 := by
      rcases zero_or_succ z with rfl | ⟨i,rfl⟩
      · exact Or.inl rfl
      · right; have hi : i<1 := by simpa [←one_add_one_eq_two] using hz
        simp [lt_one_iff_eq_zero.mp hi]
    rcases he with rfl | rfl
    · simp [sigmaTermCode_bvar,vCode]; exact numAtZero ht
    · simp [sigmaTermCode_bvar,vCode]; simpa [vCode] using numAtSucc ht 0
  · intro x hx
    have h := numAtSucc ht (1+x)
    have h1 : 2+x=1+x+1 := by rw [←one_add_one_eq_two]; ac_rfl
    rwa [h1]

theorem varTemplateExact {p : V} (hp : IsSemiformula ℒₒᵣ 1 p) :
    subst ℒₒᵣ ?[(^#(0:V)), (^#(0:V))] (template p) = p := by
  unfold template
  rw [substs_substs hp (varTemplateMap 0).2.1 (templateBoundedMap 0).2.1]
  simp [termSubstVec_cons₁]
  exact Bootstrapping.subst_eq_self hp (by simp) (by simp)

theorem varTemplateTrace {p : V} (hp : IsSemiformula ℒₒᵣ 1 p) :
    FSub (forkV 2 (vCode 0)) (sigmaFormulaCode 2 (template p)) (sigmaFormulaCode 1 p) := by
  have h := formulaSubstitutionTrace (varTemplateMap (freeVariables ℒₒᵣ (template p))) (templateSort hp) (freeBoundSelf (template p))
  rwa [varTemplateExact hp] at h

noncomputable def plusFoundationBody (p : V) : V := subst ℒₒᵣ ?[(foundationPlus : V)] p

theorem plusFoundationSort {p : V} (hp : IsSemiformula ℒₒᵣ 1 p) : IsSemiformula ℒₒᵣ 1 (plusFoundationBody p) :=
  hp.subst (IsSemitermVec.singleton.mpr plusTerm)

noncomputable def stepAssumption (p : V) : V := allCode (impCode (sigmaFormulaCode 1 p) (plusBody p))
noncomputable def liftedStepBody (p : V) : V := impCode (sigmaFormulaCode 2 (template p)) (sigmaFormulaCode 2 (template (plusFoundationBody p)))
noncomputable def liftedStepAssumption (p : V) : V := allCode (liftedStepBody p)

theorem stepAssumptionForm {p : V} (hp : IsSemiformula ℒₒᵣ 1 p) : PAForm (stepAssumption p) := paAll (paImp (paFormulaTrace 1 _ hp.isUFormula) (plusBodyForm hp))

theorem liftedStepBodyForm {p : V} (hp : IsSemiformula ℒₒᵣ 1 p) : PAForm (liftedStepBody p) :=
  paImp (paFormulaTrace 2 _ (templateSort hp).isUFormula) (paFormulaTrace 2 _ (templateSort (plusFoundationSort hp)).isUFormula)

theorem stepAssumptionLift {p : V} (hp : IsSemiformula ℒₒᵣ 1 p) : FSub 0 (stepAssumption p) (liftedStepAssumption p) := by
  have h₁ := templateTrace hp (freeBoundSelf p)
  have h₂ := templateTrace (plusFoundationSort hp) (freeBoundSelf (plusFoundationBody p))
  exact subAllTrace upSort (subImpTrace (liftSort upSort) h₁ h₂)

theorem liftedStepSpec {p : V} (hp : IsSemiformula ℒₒᵣ 1 p) : FSub (forkV 2 (vCode 0)) (liftedStepBody p) (impCode (sigmaFormulaCode 1 p) (plusBody p)) :=
  subImpTrace (atSort (hasVar 0)) (varTemplateTrace hp) (varTemplateTrace (plusFoundationSort hp))

noncomputable def universalStepProof (p : V) : V :=
  forkV 3 (forkV 6 (forkV 3 (proofSubst (sigmaFormulaCode 2 (template p)) (addTerm (vCode 0) oneCode) (succTerm (vCode 0)) stepBodyProof
    (proofApp (sigmaFormulaCode 1 p) (proofSpec (liftedStepBody p) (vCode 0) (forkV 1 0)) (forkV 1 0)))))

theorem universalStepTransport {p : V} (hp : IsSemiformula ℒₒᵣ 1 p) :
    ∃ y : V, PAForm y ∧ FSub (forkV 4 0) (sigmaFormulaCode 1 p) y ∧
      PAEmptyValid (impCode (stepAssumption p) (allCode (impCode (sigmaFormulaCode 1 p) y))) (universalStepProof p) := by
  obtain ⟨y,hy,hstep,hsub⟩ := stepFormulaAgreement hp
  have hP : PAForm (sigmaFormulaCode 1 p) := paFormulaTrace 1 _ hp.isUFormula
  have hplus := plusBodyForm hp
  have hAss := stepAssumptionForm hp
  have hLiftBody := liftedStepBodyForm hp
  have hLift := paAll hLiftBody
  let g := ctxCons (stepAssumption p) 0
  let g' := ctxCons (liftedStepAssumption p) 0
  let g'' := ctxCons (sigmaFormulaCode 1 p) g'
  have hg : HasAtom 6 g := ctxConsSort emptyCtx hAss.1
  have hg' : HasAtom 6 g' := ctxConsSort emptyCtx hLift.1
  have hg'' : HasAtom 6 g'' := ctxConsSort hg' hP.1
  have hmAss : HasAtom 18 (forkV (liftedStepAssumption p) g') := contextHead emptyCtx hLift.1
  have hmAss' : HasAtom 18 (forkV (liftedStepAssumption p) g'') := contextTail hg' hLift.1 hP.1 hmAss
  have hmP : HasAtom 18 (forkV (sigmaFormulaCode 1 p) g'') := contextHead hg' hP.1
  have hHypAss := paHyp hg'' hLift.1 hmAss'
  have hHypP := paHyp hg'' hP.1 hmP
  have hVar : HasAtom (2:V) (vCode 0) := hasVar 0
  have hSpec := paSpec hg'' hLiftBody hVar proofHypSort (liftedStepSpec hp) hHypAss
  have hSpecSort := specSort hLiftBody.1 hVar (proofHypSort (V:=V))
  have hPlus := paApp hg'' hP hplus.1 hSpecSort proofHypSort hSpec hHypP
  have hPlusSort := appSort hP.1 hSpecSort (proofHypSort (V:=V))
  have hSucc := stepTransportContext hp (freeBoundSelf (template p)) hg'' hPlusSort hPlus hsub
  have hTemplate : PAForm (sigmaFormulaCode 2 (template p)) := paFormulaTrace 2 _ (templateSort hp).isUFormula
  have hSuccSort := substSort hTemplate.1 (hasAdd hVar (hasSucc hasZero)) (hasSucc hVar) (stepBodyValid (V:=V)).2.1 hPlusSort
  have hImp := paIntro hg' hP hy.1 hSuccSort hSucc
  have hImpSort := introSort hSuccSort
  have hImpForm := paImp hP hy
  have hmap := ctxMapCons upSort (emptyCtx (V:=V)) emptyCtx (stepAssumptionLift hp) (ctxMapNil upSort)
  have hGen := paGenContext hg hg' hImpForm.1 hImpSort hmap hImp
  have hGenSort := genSort hImpSort
  have hFinal := paIntro emptyCtx hAss (paAll hImpForm).1 hGenSort hGen
  refine ⟨y,hy,hstep,paImp hAss (paAll hImpForm),introSort hGenSort,?_⟩
  simpa only [PAEmptyChecks,PAContextChecks,universalStepProof,addTerm,oneCode,zCode,succTerm,show forkV (0:V) 0=0 by simp [forkV]] using hFinal
end PeanisBridge.TraceStepUniversal
