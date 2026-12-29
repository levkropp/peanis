import PeanisBridge.TraceMultiPremise

namespace PeanisBridge.TraceLess
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceModelRepack PeanisBridge.TraceModelRelation PeanisBridge.TraceRowPreserve
open PeanisBridge.TraceRowAssembler PeanisBridge.TraceHasAtom PeanisBridge.TraceSyntaxRules PeanisBridge.TraceSharedPrefix PeanisBridge.TraceMultiPremise
open PeanisBridge.InverseTermCode
open Peanis.Self.FirstOrderTrace Peanis.Self.Symbolic
open Peanis.Self (Code Atom Clause)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem lessZeroTrace (b : V) : HasAtom 8 (forkV 0 (b+1)) := by
  have h := hasUnary 44 0 8 (.pair p_zeroN (p_s (.slot 0))) b (hasNumTrace b) (by rfl)
  simpa [p_zeroN,p_s,codeModel,Peanis.push,forkV] using h

theorem lessSuccTrace {x y : V} (h : HasAtom 8 (forkV x y)) : HasAtom 8 (forkV (x+1) (y+1)) := by
  let a₁ : V×V := (0,x)
  let a₂ : V×V := (0,y)
  let a₃ : V×V := (8,forkV x y)
  obtain ⟨a,b,K,hp,hs⟩ := sharedPrefix [a₁,a₂,a₃] (by
    intro z hz; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact hasNumTrace x
    · exact hasNumTrace y
    · exact h)
  obtain ⟨j,hj,hjS,hjV⟩ := hs a₁ (by simp)
  obtain ⟨k,hk,hkS,hkV⟩ := hs a₂ (by simp)
  obtain ⟨l,hl,hlS,hlV⟩ := hs a₃ (by simp)
  dsimp [a₁,a₂,a₃] at hjS hjV hkS hkV hlS hlV
  let g := overlay (syntaxCells 45 8 (forkV (x+1) (y+1)) x y j k) (premColumn 2:V) l
  refine finishRow a b K hp g (overlayDefinable _ (syntaxCellsDefinable _ _ _ _ _ _ _) _ _) 45 8 _ lessSucc (by rfl) ?_ ?_ ?_ ?_
  · simp [g,overlay,syntaxCells,premColumn,programBindWidth]
  · simp [g,overlay,syntaxCells,premColumn,programBindWidth]
  · simp [g,overlay,syntaxCells,premColumn,programBindWidth]
  · simp [lessSucc,rule,quantify,r_lt,r_isN,p_s,localClause,g,overlay,syntaxCells,bindColumn,premColumn,programBindWidth,
      Peanis.Self.Atom.key,Peanis.push,codeModel,forkV,hj,hk,hl,hjS,hjV,hkS,hkV,hlS,hlV]

theorem lessGapTrace (gap a : V) : HasAtom 8 (forkV a (a+gap+1)) := by
  induction a using ISigma1.sigma1_succ_induction with
  | hP => unfold forkV; definability
  | zero => simpa using lessZeroTrace gap
  | succ a ih =>
    have h := lessSuccTrace ih
    simpa [add_assoc,add_comm,add_left_comm] using h

theorem hasLessTrace {a b : V} (h : a<b) : HasAtom 8 (forkV a b) := by
  have hl : a+1≤b := succ_le_iff_lt.mpr h
  have he : a+(b-(a+1))+1=b := by
    calc
      a+(b-(a+1))+1 = (b-(a+1))+(a+1) := by ac_rfl
      _ = b := tsub_add_cancel_of_le hl
  rw [←he]
  exact lessGapTrace _ _
end PeanisBridge.TraceLess
