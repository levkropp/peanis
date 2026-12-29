import PeanisBridge.TraceSequentShift
import PeanisBridge.TraceQuantifierLogic
namespace PeanisBridge.TraceShiftReopen
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode PeanisBridge.TracePAFormula PeanisBridge.TracePropEntailment PeanisBridge.TraceSequentFold PeanisBridge.TraceSequentLogic PeanisBridge.TraceSequentInitial PeanisBridge.TraceSequentInsert PeanisBridge.TraceSequentElim PeanisBridge.TraceFreeShiftFormula PeanisBridge.TraceFormulaSubRules PeanisBridge.TraceTermSubRules PeanisBridge.TraceReopenFormula PeanisBridge.TraceQuantifierLogic PeanisBridge.TraceNumSub PeanisBridge.TraceStepEquality PeanisBridge.TraceTermSyntax
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
local instance sequentCodeDefinable : 𝚺ᴬ₁-Function₁ (sequentCode : V→V) := by unfold sequentCode; definability
local instance orCodeDefinable : 𝚺ᴬ₁-Function₂ (orCode : V→V→V) := orCode.defined.to_definable
local instance forkVDefinable : 𝚺ᴬ₁-Function₂ (forkV : V→V→V) := forkV.defined.to_definable

theorem reopenBot : Reopenable (0:V) 0 :=
  ⟨paBot,paBot,subBotTrace (liftSort upSort),subBotTrace (atSort (hasVar 0))⟩

theorem reopenOr {p p' q q' : V} (hp : Reopenable p p') (hq : Reopenable q q') :
    Reopenable (orCode p q) (orCode p' q') := reopenImp (reopenNeg hp) hq

theorem seqAccShiftReopen {s : V} (hs : IsFormulaSet ℒₒᵣ s) (k : V) :
    ∃ q q' : V, Reopenable q q' ∧ FSub 0 (seqAcc s k) q ∧
      ImpValid q (sequentCode (setShift ℒₒᵣ s)) ∧
      ∀ p<k, p∈s → ImpValid (sigmaFormulaCode 0 (shift ℒₒᵣ p)) q := by
  have hss := hs.setShift
  have hform := sequentForm hss
  induction k using ISigma1.sigma1_succ_induction with
  | hP => unfold Reopenable FSub ImpValid impCode; aesop (config := { terminal := true, maxRuleApplications := 300, maxRuleApplicationDepth := 100 }) (rule_sets := [Definability])
  | zero =>
    refine ⟨0,0,reopenBot,?_,botImplies hform,?_⟩
    · simpa using subBotTrace (V:=V) upSort
    · intro p hp; exact False.elim (not_lt_zero hp)
  | succ k ih =>
    obtain ⟨q,q',hR,hsub,hforward,hmember⟩ := ih
    have hq := hR.1
    rw [seqAcc_succ]
    by_cases hm : k∈s
    · have hk := hs k hm
      have hkF := paFormulaTrace 0 _ hk.shift.isUFormula
      obtain ⟨r,hKr⟩ := reopenFormula hk.shift
      have hS : FSub 0 (sigmaFormulaCode 0 k) (sigmaFormulaCode 0 (shift ℒₒᵣ k)) := by simpa using freeShiftFormula hk
      have hK := sequentMember hss (shift_mem_setShift hm)
      refine ⟨orCode (sigmaFormulaCode 0 (shift ℒₒᵣ k)) q,orCode r q',reopenOr hKr hR,?_,orElim hkF hq hform hK hforward,?_⟩
      · simpa [hm] using subOrTrace upSort hS hsub
      · intro p hp hpM
        rcases lt_or_eq_of_le (lt_succ_iff_le.mp hp) with hlt | heq
        · exact impTrans (paFormulaTrace 0 _ (hs p hpM).shift.isUFormula) hq (paOr hkF hq) (hmember p hlt hpM) (orRight hkF hq)
        · subst p; exact orLeft hkF hq
    · refine ⟨q,q',hR,by simpa [hm] using hsub,hforward,?_⟩
      intro p hp hpM
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hp) with hlt | heq
      · exact hmember p hlt hpM
      · subst p; exact False.elim (hm hpM)

theorem sequentShiftReopen {s : V} (hs : IsFormulaSet ℒₒᵣ s) :
    ∃ q q' : V, Reopenable q q' ∧ FSub 0 (sequentCode s) q ∧ EquivalentCode q (sequentCode (setShift ℒₒᵣ s)) := by
  obtain ⟨q,q',hR,hsub,hforward,hmember⟩ := seqAccShiftReopen hs s
  refine ⟨q,q',hR,hsub,hforward,sequentElim hs.setShift hR.1 ?_⟩
  intro p hp
  obtain ⟨x,hx,rfl⟩ := mem_setShift_iff.mp hp
  exact hmember x (lt_of_mem hx) hx

end PeanisBridge.TraceShiftReopen
