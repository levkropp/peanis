import PeanisBridge.TraceSequentPropositional
import PeanisBridge.TraceBaseMaps
namespace PeanisBridge.TraceSequentExs
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode PeanisBridge.TracePAFormula PeanisBridge.TracePropCombinators PeanisBridge.TracePropComplete PeanisBridge.TracePropEntailment PeanisBridge.TraceNNFLogic PeanisBridge.TraceNNFExact PeanisBridge.TraceSequentFold PeanisBridge.TraceSequentLogic PeanisBridge.TraceSequentInitial PeanisBridge.TraceSequentInsert PeanisBridge.TraceSequentPropositional PeanisBridge.TraceLogicalProof PeanisBridge.TraceGenEmpty PeanisBridge.TraceSpecProof PeanisBridge.TraceNumSub PeanisBridge.TraceFormulaSubRules PeanisBridge.TraceHasAtom PeanisBridge.TraceBaseMaps PeanisBridge.TraceFormulaScope PeanisBridge.TraceStepUniversal PeanisBridge.TraceTermSyntax PeanisBridge.TracePlusInduction
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
local infixr:30 " ⟶ " => TForm.imp

theorem forallSpec {p q t : V} (hp : PAForm p) (hq : PAForm q) (ht : HasAtom 2 t) (hs : FSub (forkV 2 t) p q) : ImpValid (allCode p) q := by
  have hP := paAll hp
  let g := ctxCons (allCode p) 0
  have hg : HasAtom 6 g := ctxConsSort emptyCtx hP.1
  have hh := paHyp hg hP.1 (contextHead (emptyCtx (V:=V)) hP.1)
  have hsp := paSpec hg hp ht proofHypSort hs hh
  have hsort := specSort hp.1 ht (proofHypSort (V:=V))
  have hfinal := paIntro emptyCtx hP hq.1 hsort hsp
  refine ⟨forkV 3 (proofSpec p t (forkV 1 0)),paImp hP hq,introSort hsort,?_⟩
  simpa only [PAEmptyChecks,PAContextChecks,show forkV (0:V) 0=0 by simp [forkV]] using hfinal

theorem existsSpec {p q t : V} (hp : PAForm p) (hq : PAForm q) (ht : HasAtom 2 t) (hs : FSub (forkV 2 t) p q) : ImpValid q (exCode p) := by
  have h := forallSpec (paNeg hp) (paNeg hq) ht (subNegTrace (atSort ht) hs)
  let ρ := rho4 (allCode (negCode p)) q q q
  have H := rho4Good (paAll (paNeg hp)) hq hq hq
  have h' := autoProp ρ H [a⟶b.neg] (b⟶a.neg)
    (by intro f hf; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hf; subst f; simpa [ρ,rho4,ImpValid] using h)
    (by intro v; cases h0:v 0 <;> cases h1:v 1 <;> simp [foldImp,TForm.evalBool,TForm.neg,h0,h1])
  simpa [ρ,rho4,ImpValid,exCode] using h'

theorem sequentExs {s p t : V} (hs : IsFormulaSet ℒₒᵣ s) (hm : (^∃ p)∈s) (ht : IsSemiterm ℒₒᵣ 0 t) (hd : ProvableCode (sequentCode (insert (substs1 ℒₒᵣ t p) s))) : ProvableCode (sequentCode s) := by
  have hE : IsSemiformula ℒₒᵣ 0 (^∃ p) := hs _ hm
  have hp : IsSemiformula ℒₒᵣ 1 p := by simpa using hE
  have hpt := IsSemiformula.substs1 ht hp
  have hpF := paFormulaTrace 1 _ hp.isUFormula
  have hptF := paFormulaTrace 0 _ hpt.isUFormula
  have htF := hasTermTrace 0 _ ht.isUTerm
  have hsub := specializeFormulaTrace ht hp (freeBoundSelf p)
  have he := existsSpec hpF hptF htF (by simpa [substs1] using hsub)
  have hsF := sequentForm hs
  have hmem := sequentMember hs hm
  rw [sigmaFormulaCode_ex _ hp.isUFormula,zero_add] at hmem
  have hP := impTrans hptF (paEx hpF) hsF he hmem
  have hD := provableInsert hs hpt hd
  let ρ := rho4 (sigmaFormulaCode 0 (substs1 ℒₒᵣ t p)) (sequentCode s) (sequentCode s) (sequentCode s)
  have H := rho4Good hptF hsF hsF hsF
  have h := autoProp ρ H [a.disj b,a⟶b] b
    (by intro t ht; simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht; rcases ht with rfl|rfl
        · simpa [ρ,rho4] using hD
        · simpa [ρ,rho4,ImpValid] using hP)
    (by intro v; cases h0:v 0 <;> cases h1:v 1 <;> simp [foldImp,TForm.evalBool,TForm.neg,TForm.disj,h0,h1])
  simpa [ρ,rho4] using h
end PeanisBridge.TraceSequentExs
