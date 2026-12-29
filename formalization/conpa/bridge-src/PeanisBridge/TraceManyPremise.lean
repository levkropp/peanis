import PeanisBridge.TraceLess

namespace PeanisBridge.TraceManyPremise
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceModelRepack PeanisBridge.TraceModelRelation PeanisBridge.TraceRowPreserve
open PeanisBridge.TraceRowAssembler PeanisBridge.TraceHasAtom PeanisBridge.TraceSyntaxRules PeanisBridge.TraceSharedPrefix PeanisBridge.TraceMultiPremise
open Peanis.Self.FirstOrderTrace Peanis.Self.Symbolic
open Peanis.Self (Code Atom Clause)
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def overlayMany : List (Nat×V) → V→V
  | [] => fun _=>0
  | (i,v)::xs=>overlay (overlayMany xs) (i:V) v

theorem overlayManyDefinable (xs : List (Nat×V)) : 𝚺ᴬ₁-Function₁ (overlayMany xs) := by
  induction xs with
  | nil => unfold overlayMany; definability
  | cons x xs ih =>
    rcases x with ⟨i,v⟩
    exact overlayDefinable _ ih (i:V) v

theorem hasThreeTwo (idx s0 s1 s2 out : Nat) (p0 p1 p2 output : Code) (x0 x1 : V)
    (h0 : HasAtom (s0:V) (codeModel (Peanis.push x1 (Peanis.push x0 (fun _=>0))) p0))
    (h1 : HasAtom (s1:V) (codeModel (Peanis.push x1 (Peanis.push x0 (fun _=>0))) p1))
    (h2 : HasAtom (s2:V) (codeModel (Peanis.push x1 (Peanis.push x0 (fun _=>0))) p2))
    (hidx : ruleAt ruleList idx = some (rule 2 [⟨s0,p0,none⟩, ⟨s1,p1,none⟩, ⟨s2,p2,none⟩] ⟨out,output,none⟩)) :
    HasAtom (out:V) (codeModel (Peanis.push x1 (Peanis.push x0 (fun _=>0))) output) := by
  let σ : Nat→V := (Peanis.push x1 (Peanis.push x0 (fun _=>0)))
  let a0 : V×V := ((s0:V),codeModel σ p0)
  let a1 : V×V := ((s1:V),codeModel σ p1)
  let a2 : V×V := ((s2:V),codeModel σ p2)
  obtain ⟨a,b,K,hp,hs⟩ := sharedPrefix [a0, a1, a2] (by
    intro z hz; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> assumption)
  obtain ⟨j0,hj0,hs0,hv0⟩ := hs a0 (by simp)
  obtain ⟨j1,hj1,hs1,hv1⟩ := hs a1 (by simp)
  obtain ⟨j2,hj2,hs2,hv2⟩ := hs a2 (by simp)
  dsimp [a0, a1, a2] at hs0 hv0 hs1 hv1 hs2 hv2
  let cells : List (Nat×V) := [(0,(idx:V)), (1,(out:V)), (2,codeModel σ output), (bindColumn 0,x0), (bindColumn 1,x1), (premColumn 0,j0), (premColumn 1,j1), (premColumn 2,j2)]
  let g := overlayMany cells
  refine finishRow a b K hp g (overlayManyDefinable cells) idx out _ _ hidx ?_ ?_ ?_ ?_
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [rule,quantify,localClause,g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,
      Peanis.Self.Atom.key,σ,hj0,hs0,hv0,hj1,hs1,hv1,hj2,hs2,hv2]

theorem hasFiveThree (idx s0 s1 s2 s3 s4 out : Nat) (p0 p1 p2 p3 p4 output : Code) (x0 x1 x2 : V)
    (h0 : HasAtom (s0:V) (codeModel (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))) p0))
    (h1 : HasAtom (s1:V) (codeModel (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))) p1))
    (h2 : HasAtom (s2:V) (codeModel (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))) p2))
    (h3 : HasAtom (s3:V) (codeModel (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))) p3))
    (h4 : HasAtom (s4:V) (codeModel (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))) p4))
    (hidx : ruleAt ruleList idx = some (rule 3 [⟨s0,p0,none⟩, ⟨s1,p1,none⟩, ⟨s2,p2,none⟩, ⟨s3,p3,none⟩, ⟨s4,p4,none⟩] ⟨out,output,none⟩)) :
    HasAtom (out:V) (codeModel (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))) output) := by
  let σ : Nat→V := (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))
  let a0 : V×V := ((s0:V),codeModel σ p0)
  let a1 : V×V := ((s1:V),codeModel σ p1)
  let a2 : V×V := ((s2:V),codeModel σ p2)
  let a3 : V×V := ((s3:V),codeModel σ p3)
  let a4 : V×V := ((s4:V),codeModel σ p4)
  obtain ⟨a,b,K,hp,hs⟩ := sharedPrefix [a0, a1, a2, a3, a4] (by
    intro z hz; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption)
  obtain ⟨j0,hj0,hs0,hv0⟩ := hs a0 (by simp)
  obtain ⟨j1,hj1,hs1,hv1⟩ := hs a1 (by simp)
  obtain ⟨j2,hj2,hs2,hv2⟩ := hs a2 (by simp)
  obtain ⟨j3,hj3,hs3,hv3⟩ := hs a3 (by simp)
  obtain ⟨j4,hj4,hs4,hv4⟩ := hs a4 (by simp)
  dsimp [a0, a1, a2, a3, a4] at hs0 hv0 hs1 hv1 hs2 hv2 hs3 hv3 hs4 hv4
  let cells : List (Nat×V) := [(0,(idx:V)), (1,(out:V)), (2,codeModel σ output), (bindColumn 0,x0), (bindColumn 1,x1), (bindColumn 2,x2), (premColumn 0,j0), (premColumn 1,j1), (premColumn 2,j2), (premColumn 3,j3), (premColumn 4,j4)]
  let g := overlayMany cells
  refine finishRow a b K hp g (overlayManyDefinable cells) idx out _ _ hidx ?_ ?_ ?_ ?_
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [rule,quantify,localClause,g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,
      Peanis.Self.Atom.key,σ,hj0,hs0,hv0,hj1,hs1,hv1,hj2,hs2,hv2,hj3,hs3,hv3,hj4,hs4,hv4]

theorem hasFourThree (idx s0 s1 s2 s3 out : Nat) (p0 p1 p2 p3 output : Code) (x0 x1 x2 : V)
    (h0 : HasAtom (s0:V) (codeModel (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))) p0))
    (h1 : HasAtom (s1:V) (codeModel (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))) p1))
    (h2 : HasAtom (s2:V) (codeModel (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))) p2))
    (h3 : HasAtom (s3:V) (codeModel (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))) p3))
    (hidx : ruleAt ruleList idx = some (rule 3 [⟨s0,p0,none⟩, ⟨s1,p1,none⟩, ⟨s2,p2,none⟩, ⟨s3,p3,none⟩] ⟨out,output,none⟩)) :
    HasAtom (out:V) (codeModel (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))) output) := by
  let σ : Nat→V := (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))
  let a0 : V×V := ((s0:V),codeModel σ p0)
  let a1 : V×V := ((s1:V),codeModel σ p1)
  let a2 : V×V := ((s2:V),codeModel σ p2)
  let a3 : V×V := ((s3:V),codeModel σ p3)
  obtain ⟨a,b,K,hp,hs⟩ := sharedPrefix [a0, a1, a2, a3] (by
    intro z hz; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption)
  obtain ⟨j0,hj0,hs0,hv0⟩ := hs a0 (by simp)
  obtain ⟨j1,hj1,hs1,hv1⟩ := hs a1 (by simp)
  obtain ⟨j2,hj2,hs2,hv2⟩ := hs a2 (by simp)
  obtain ⟨j3,hj3,hs3,hv3⟩ := hs a3 (by simp)
  dsimp [a0, a1, a2, a3] at hs0 hv0 hs1 hv1 hs2 hv2 hs3 hv3
  let cells : List (Nat×V) := [(0,(idx:V)), (1,(out:V)), (2,codeModel σ output), (bindColumn 0,x0), (bindColumn 1,x1), (bindColumn 2,x2), (premColumn 0,j0), (premColumn 1,j1), (premColumn 2,j2), (premColumn 3,j3)]
  let g := overlayMany cells
  refine finishRow a b K hp g (overlayManyDefinable cells) idx out _ _ hidx ?_ ?_ ?_ ?_
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [rule,quantify,localClause,g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,
      Peanis.Self.Atom.key,σ,hj0,hs0,hv0,hj1,hs1,hv1,hj2,hs2,hv2,hj3,hs3,hv3]

theorem hasSixFour (idx s0 s1 s2 s3 s4 s5 out : Nat) (p0 p1 p2 p3 p4 p5 output : Code) (x0 x1 x2 x3 : V)
    (h0 : HasAtom (s0:V) (codeModel (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))) p0))
    (h1 : HasAtom (s1:V) (codeModel (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))) p1))
    (h2 : HasAtom (s2:V) (codeModel (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))) p2))
    (h3 : HasAtom (s3:V) (codeModel (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))) p3))
    (h4 : HasAtom (s4:V) (codeModel (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))) p4))
    (h5 : HasAtom (s5:V) (codeModel (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))) p5))
    (hidx : ruleAt ruleList idx = some (rule 4 [⟨s0,p0,none⟩, ⟨s1,p1,none⟩, ⟨s2,p2,none⟩, ⟨s3,p3,none⟩, ⟨s4,p4,none⟩, ⟨s5,p5,none⟩] ⟨out,output,none⟩)) :
    HasAtom (out:V) (codeModel (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))) output) := by
  let σ : Nat→V := (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))
  let a0 : V×V := ((s0:V),codeModel σ p0)
  let a1 : V×V := ((s1:V),codeModel σ p1)
  let a2 : V×V := ((s2:V),codeModel σ p2)
  let a3 : V×V := ((s3:V),codeModel σ p3)
  let a4 : V×V := ((s4:V),codeModel σ p4)
  let a5 : V×V := ((s5:V),codeModel σ p5)
  obtain ⟨a,b,K,hp,hs⟩ := sharedPrefix [a0, a1, a2, a3, a4, a5] (by
    intro z hz; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
  obtain ⟨j0,hj0,hs0,hv0⟩ := hs a0 (by simp)
  obtain ⟨j1,hj1,hs1,hv1⟩ := hs a1 (by simp)
  obtain ⟨j2,hj2,hs2,hv2⟩ := hs a2 (by simp)
  obtain ⟨j3,hj3,hs3,hv3⟩ := hs a3 (by simp)
  obtain ⟨j4,hj4,hs4,hv4⟩ := hs a4 (by simp)
  obtain ⟨j5,hj5,hs5,hv5⟩ := hs a5 (by simp)
  dsimp [a0, a1, a2, a3, a4, a5] at hs0 hv0 hs1 hv1 hs2 hv2 hs3 hv3 hs4 hv4 hs5 hv5
  let cells : List (Nat×V) := [(0,(idx:V)), (1,(out:V)), (2,codeModel σ output), (bindColumn 0,x0), (bindColumn 1,x1), (bindColumn 2,x2), (bindColumn 3,x3), (premColumn 0,j0), (premColumn 1,j1), (premColumn 2,j2), (premColumn 3,j3), (premColumn 4,j4), (premColumn 5,j5)]
  let g := overlayMany cells
  refine finishRow a b K hp g (overlayManyDefinable cells) idx out _ _ hidx ?_ ?_ ?_ ?_
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [rule,quantify,localClause,g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,
      Peanis.Self.Atom.key,σ,hj0,hs0,hv0,hj1,hs1,hv1,hj2,hs2,hv2,hj3,hs3,hv3,hj4,hs4,hv4,hj5,hs5,hv5]

end PeanisBridge.TraceManyPremise
