import PeanisBridge.TraceShiftReopen
import PeanisBridge.TraceFreeIdentityFormula
import PeanisBridge.TraceSequentPropositional
namespace PeanisBridge.TraceSequentAll
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode PeanisBridge.TracePAFormula PeanisBridge.TracePropCombinators PeanisBridge.TracePropComplete PeanisBridge.TracePropEntailment PeanisBridge.TraceNNFLogic PeanisBridge.TraceSequentFold PeanisBridge.TraceSequentLogic PeanisBridge.TraceSequentInitial PeanisBridge.TraceSequentInsert PeanisBridge.TraceSequentPropositional PeanisBridge.TraceShiftReopen PeanisBridge.TraceFreeIdentityFormula PeanisBridge.TraceHasAtom PeanisBridge.TraceTermSubRules PeanisBridge.TraceFormulaSubRules PeanisBridge.TraceGenEmpty PeanisBridge.TraceLogicalProof PeanisBridge.TraceContextGen PeanisBridge.TracePlusInduction PeanisBridge.TraceReopenFormula PeanisBridge.TraceQuantifierLogic
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
local infixr:30 " ⟶ " => TForm.imp

theorem forallFromShift {p q : V} (hp : PAForm p) (hq : PAForm q) (h : FSub 0 p q) : ImpValid p (allCode q) := by
  let g := ctxCons p 0
  let g' := ctxCons q 0
  have hg : HasAtom 6 g := ctxConsSort emptyCtx hp.1
  have hg' : HasAtom 6 g' := ctxConsSort emptyCtx hq.1
  have hm := ctxMapCons upSort (emptyCtx (V:=V)) emptyCtx h (ctxMapNil upSort)
  have hHyp := paHyp hg' hq.1 (contextHead (emptyCtx (V:=V)) hq.1)
  have hAll := paGenContext hg hg' hq.1 proofHypSort hm hHyp
  have hsort := genSort (proofHypSort (V:=V))
  have hFinal := paIntro emptyCtx hp (paAll hq).1 hsort hAll
  refine ⟨forkV 3 (forkV 6 (forkV 1 0)),paImp hp (paAll hq),introSort hsort,?_⟩
  simpa only [PAEmptyChecks,PAContextChecks,show forkV (0:V) 0=0 by simp [forkV]] using hFinal

theorem sequentAll {s p : V} (hs : IsFormulaSet ℒₒᵣ s) (hm : (^∀ p)∈s)
    (hd : ProvableCode (sequentCode (insert (free ℒₒᵣ p) (setShift ℒₒᵣ s)))) : ProvableCode (sequentCode s) := by
  have hA := hs _ hm
  have hp : IsSemiformula ℒₒᵣ 1 p := by simpa using hA
  let P := sigmaFormulaCode 1 p
  let S := sequentCode s
  have hP : PAForm P := paFormulaTrace 1 _ hp.isUFormula
  have hS : PAForm S := sequentForm hs
  obtain ⟨q,q',hR,hsub,heq⟩ := sequentShiftReopen hs
  have hq := hR.1
  have hD := provableInsert hs.setShift hp.free hd
  rw [←freeIdentityFormula hp] at hD
  have hD' := provableMP (paOr hP (sequentForm hs.setShift)) (paOr hP hq)
      (orMono hP (sequentForm hs.setShift) hP hq (impRefl hP) heq.2) hD
  have hDP : ProvableCode (impCode (negCode q) P) := by
    let ρ := rho4 P q q q
    have h := autoProp ρ (rho4Good hP hq hq hq) [a.disj b] (b.neg⟶a)
      (by intro t ht; simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht; subst t; simpa [ρ,rho4] using hD')
      (by intro v; cases h0:v 0 <;> cases h1:v 1 <;> simp [foldImp,TForm.evalBool,TForm.disj,TForm.neg,h0,h1])
    simpa [ρ,rho4] using h
  obtain ⟨P',hRP⟩ := reopenFormula hp
  obtain ⟨d,hd⟩ := hDP
  have hAll : ImpValid (allCode (negCode q)) (allCode P) := ⟨_,forallMono (reopenNeg hR) hRP hd⟩
  have hN := forallFromShift (paNeg hS) (paNeg hq) (subNegTrace upSort hsub)
  have hNS := impTrans (paNeg hS) (paAll (paNeg hq)) (paAll hP) hN hAll
  have hmember := sequentMember hs hm
  rw [sigmaFormulaCode_all _ hp.isUFormula,zero_add] at hmember
  have hFinal := impTrans (paNeg hS) (paAll hP) hS hNS hmember
  let ρ := rho4 S S S S
  have h := autoProp ρ (rho4Good hS hS hS hS) [a.neg⟶a] a
    (by intro t ht; simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht; subst t; simpa [ρ,rho4,ImpValid] using hFinal)
    (by intro v; cases h0:v 0 <;> simp [foldImp,TForm.evalBool,TForm.neg,h0])
  simpa [ρ,rho4] using h
end PeanisBridge.TraceSequentAll
