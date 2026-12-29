import PeanisBridge.TraceFormulaScope

namespace PeanisBridge.TraceActualAtoms
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceModelRepack PeanisBridge.TraceModelRelation PeanisBridge.TraceRowPreserve
open PeanisBridge.TraceRowAssembler PeanisBridge.TraceHasAtom PeanisBridge.TraceSyntaxRules PeanisBridge.TraceSharedPrefix PeanisBridge.TraceMultiPremise PeanisBridge.TraceManyPremise
open Peanis.Self.FirstOrderTrace Peanis.Self.Symbolic
open Peanis.Self (Code Atom Clause)
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem actualNullary (idx : Nat) (output : Atom) (hidx : ruleAt ruleList idx = some (rule 0 [] output)) :
    HasAtom (output.symbol:V) (codeModel (fun _=>0) output.key) := by
  apply syntaxFinish 0 0 0 (fun row hr=>False.elim (not_lt_zero hr)) idx output.symbol _ 0 0 0 0 _ hidx
  simp [rule,quantify,localClause,syntaxCells]

theorem actualUnary (idx : Nat) (p0 output : Atom) (x0 : V)
    (h0 : HasAtom (p0.symbol:V) (codeModel (Peanis.push x0 (fun _=>0)) p0.key))
    (hidx : ruleAt ruleList idx = some (rule 1 [p0] output)) :
    HasAtom (output.symbol:V) (codeModel (Peanis.push x0 (fun _=>0)) output.key) := by
  let σ : Nat→V := (Peanis.push x0 (fun _=>0))
  let a0 : V×V := ((p0.symbol:V),codeModel σ p0.key)
  obtain ⟨a,b,K,hp,hs⟩ := sharedPrefix [a0] (by
    intro z hz; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
    rcases hz with rfl <;> assumption)
  obtain ⟨j0,hj0,hs0,hv0⟩ := hs a0 (by simp)
  dsimp [a0] at hs0 hv0
  let cells : List (Nat×V) := [(0,(idx:V)), (1,(output.symbol:V)), (2,codeModel σ output.key), (bindColumn 0,x0), (premColumn 0,j0)]
  let g := overlayMany cells
  refine finishRow a b K hp g (overlayManyDefinable cells) idx output.symbol _ _ hidx ?_ ?_ ?_ ?_
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [rule,quantify,localClause,g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ,hj0,hs0,hv0]

theorem actualBinary (idx : Nat) (p0 p1 output : Atom) (x0 x1 : V)
    (h0 : HasAtom (p0.symbol:V) (codeModel (Peanis.push x1 (Peanis.push x0 (fun _=>0))) p0.key))
    (h1 : HasAtom (p1.symbol:V) (codeModel (Peanis.push x1 (Peanis.push x0 (fun _=>0))) p1.key))
    (hidx : ruleAt ruleList idx = some (rule 2 [p0, p1] output)) :
    HasAtom (output.symbol:V) (codeModel (Peanis.push x1 (Peanis.push x0 (fun _=>0))) output.key) := by
  let σ : Nat→V := (Peanis.push x1 (Peanis.push x0 (fun _=>0)))
  let a0 : V×V := ((p0.symbol:V),codeModel σ p0.key)
  let a1 : V×V := ((p1.symbol:V),codeModel σ p1.key)
  obtain ⟨a,b,K,hp,hs⟩ := sharedPrefix [a0, a1] (by
    intro z hz; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
    rcases hz with rfl | rfl <;> assumption)
  obtain ⟨j0,hj0,hs0,hv0⟩ := hs a0 (by simp)
  obtain ⟨j1,hj1,hs1,hv1⟩ := hs a1 (by simp)
  dsimp [a0, a1] at hs0 hv0 hs1 hv1
  let cells : List (Nat×V) := [(0,(idx:V)), (1,(output.symbol:V)), (2,codeModel σ output.key), (bindColumn 0,x0), (bindColumn 1,x1), (premColumn 0,j0), (premColumn 1,j1)]
  let g := overlayMany cells
  refine finishRow a b K hp g (overlayManyDefinable cells) idx output.symbol _ _ hidx ?_ ?_ ?_ ?_
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [rule,quantify,localClause,g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ,hj0,hs0,hv0,hj1,hs1,hv1]

theorem actualTwoOne (idx : Nat) (p0 p1 output : Atom) (x0 : V)
    (h0 : HasAtom (p0.symbol:V) (codeModel (Peanis.push x0 (fun _=>0)) p0.key))
    (h1 : HasAtom (p1.symbol:V) (codeModel (Peanis.push x0 (fun _=>0)) p1.key))
    (hidx : ruleAt ruleList idx = some (rule 1 [p0, p1] output)) :
    HasAtom (output.symbol:V) (codeModel (Peanis.push x0 (fun _=>0)) output.key) := by
  let σ : Nat→V := (Peanis.push x0 (fun _=>0))
  let a0 : V×V := ((p0.symbol:V),codeModel σ p0.key)
  let a1 : V×V := ((p1.symbol:V),codeModel σ p1.key)
  obtain ⟨a,b,K,hp,hs⟩ := sharedPrefix [a0, a1] (by
    intro z hz; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
    rcases hz with rfl | rfl <;> assumption)
  obtain ⟨j0,hj0,hs0,hv0⟩ := hs a0 (by simp)
  obtain ⟨j1,hj1,hs1,hv1⟩ := hs a1 (by simp)
  dsimp [a0, a1] at hs0 hv0 hs1 hv1
  let cells : List (Nat×V) := [(0,(idx:V)), (1,(output.symbol:V)), (2,codeModel σ output.key), (bindColumn 0,x0), (premColumn 0,j0), (premColumn 1,j1)]
  let g := overlayMany cells
  refine finishRow a b K hp g (overlayManyDefinable cells) idx output.symbol _ _ hidx ?_ ?_ ?_ ?_
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [rule,quantify,localClause,g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ,hj0,hs0,hv0,hj1,hs1,hv1]

theorem actualThreeTwo (idx : Nat) (p0 p1 p2 output : Atom) (x0 x1 : V)
    (h0 : HasAtom (p0.symbol:V) (codeModel (Peanis.push x1 (Peanis.push x0 (fun _=>0))) p0.key))
    (h1 : HasAtom (p1.symbol:V) (codeModel (Peanis.push x1 (Peanis.push x0 (fun _=>0))) p1.key))
    (h2 : HasAtom (p2.symbol:V) (codeModel (Peanis.push x1 (Peanis.push x0 (fun _=>0))) p2.key))
    (hidx : ruleAt ruleList idx = some (rule 2 [p0, p1, p2] output)) :
    HasAtom (output.symbol:V) (codeModel (Peanis.push x1 (Peanis.push x0 (fun _=>0))) output.key) := by
  let σ : Nat→V := (Peanis.push x1 (Peanis.push x0 (fun _=>0)))
  let a0 : V×V := ((p0.symbol:V),codeModel σ p0.key)
  let a1 : V×V := ((p1.symbol:V),codeModel σ p1.key)
  let a2 : V×V := ((p2.symbol:V),codeModel σ p2.key)
  obtain ⟨a,b,K,hp,hs⟩ := sharedPrefix [a0, a1, a2] (by
    intro z hz; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> assumption)
  obtain ⟨j0,hj0,hs0,hv0⟩ := hs a0 (by simp)
  obtain ⟨j1,hj1,hs1,hv1⟩ := hs a1 (by simp)
  obtain ⟨j2,hj2,hs2,hv2⟩ := hs a2 (by simp)
  dsimp [a0, a1, a2] at hs0 hv0 hs1 hv1 hs2 hv2
  let cells : List (Nat×V) := [(0,(idx:V)), (1,(output.symbol:V)), (2,codeModel σ output.key), (bindColumn 0,x0), (bindColumn 1,x1), (premColumn 0,j0), (premColumn 1,j1), (premColumn 2,j2)]
  let g := overlayMany cells
  refine finishRow a b K hp g (overlayManyDefinable cells) idx output.symbol _ _ hidx ?_ ?_ ?_ ?_
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [rule,quantify,localClause,g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ,hj0,hs0,hv0,hj1,hs1,hv1,hj2,hs2,hv2]

theorem actualFourThree (idx : Nat) (p0 p1 p2 p3 output : Atom) (x0 x1 x2 : V)
    (h0 : HasAtom (p0.symbol:V) (codeModel (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))) p0.key))
    (h1 : HasAtom (p1.symbol:V) (codeModel (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))) p1.key))
    (h2 : HasAtom (p2.symbol:V) (codeModel (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))) p2.key))
    (h3 : HasAtom (p3.symbol:V) (codeModel (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))) p3.key))
    (hidx : ruleAt ruleList idx = some (rule 3 [p0, p1, p2, p3] output)) :
    HasAtom (output.symbol:V) (codeModel (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))) output.key) := by
  let σ : Nat→V := (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))
  let a0 : V×V := ((p0.symbol:V),codeModel σ p0.key)
  let a1 : V×V := ((p1.symbol:V),codeModel σ p1.key)
  let a2 : V×V := ((p2.symbol:V),codeModel σ p2.key)
  let a3 : V×V := ((p3.symbol:V),codeModel σ p3.key)
  obtain ⟨a,b,K,hp,hs⟩ := sharedPrefix [a0, a1, a2, a3] (by
    intro z hz; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption)
  obtain ⟨j0,hj0,hs0,hv0⟩ := hs a0 (by simp)
  obtain ⟨j1,hj1,hs1,hv1⟩ := hs a1 (by simp)
  obtain ⟨j2,hj2,hs2,hv2⟩ := hs a2 (by simp)
  obtain ⟨j3,hj3,hs3,hv3⟩ := hs a3 (by simp)
  dsimp [a0, a1, a2, a3] at hs0 hv0 hs1 hv1 hs2 hv2 hs3 hv3
  let cells : List (Nat×V) := [(0,(idx:V)), (1,(output.symbol:V)), (2,codeModel σ output.key), (bindColumn 0,x0), (bindColumn 1,x1), (bindColumn 2,x2), (premColumn 0,j0), (premColumn 1,j1), (premColumn 2,j2), (premColumn 3,j3)]
  let g := overlayMany cells
  refine finishRow a b K hp g (overlayManyDefinable cells) idx output.symbol _ _ hidx ?_ ?_ ?_ ?_
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [rule,quantify,localClause,g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ,hj0,hs0,hv0,hj1,hs1,hv1,hj2,hs2,hv2,hj3,hs3,hv3]

theorem actualSixFour (idx : Nat) (p0 p1 p2 p3 p4 p5 output : Atom) (x0 x1 x2 x3 : V)
    (h0 : HasAtom (p0.symbol:V) (codeModel (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))) p0.key))
    (h1 : HasAtom (p1.symbol:V) (codeModel (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))) p1.key))
    (h2 : HasAtom (p2.symbol:V) (codeModel (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))) p2.key))
    (h3 : HasAtom (p3.symbol:V) (codeModel (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))) p3.key))
    (h4 : HasAtom (p4.symbol:V) (codeModel (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))) p4.key))
    (h5 : HasAtom (p5.symbol:V) (codeModel (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))) p5.key))
    (hidx : ruleAt ruleList idx = some (rule 4 [p0, p1, p2, p3, p4, p5] output)) :
    HasAtom (output.symbol:V) (codeModel (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))) output.key) := by
  let σ : Nat→V := (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))
  let a0 : V×V := ((p0.symbol:V),codeModel σ p0.key)
  let a1 : V×V := ((p1.symbol:V),codeModel σ p1.key)
  let a2 : V×V := ((p2.symbol:V),codeModel σ p2.key)
  let a3 : V×V := ((p3.symbol:V),codeModel σ p3.key)
  let a4 : V×V := ((p4.symbol:V),codeModel σ p4.key)
  let a5 : V×V := ((p5.symbol:V),codeModel σ p5.key)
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
  let cells : List (Nat×V) := [(0,(idx:V)), (1,(output.symbol:V)), (2,codeModel σ output.key), (bindColumn 0,x0), (bindColumn 1,x1), (bindColumn 2,x2), (bindColumn 3,x3), (premColumn 0,j0), (premColumn 1,j1), (premColumn 2,j2), (premColumn 3,j3), (premColumn 4,j4), (premColumn 5,j5)]
  let g := overlayMany cells
  refine finishRow a b K hp g (overlayManyDefinable cells) idx output.symbol _ _ hidx ?_ ?_ ?_ ?_
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [rule,quantify,localClause,g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ,hj0,hs0,hv0,hj1,hs1,hv1,hj2,hs2,hv2,hj3,hs3,hv3,hj4,hs4,hv4,hj5,hs5,hv5]

theorem actualSixFive (idx : Nat) (p0 p1 p2 p3 p4 p5 output : Atom) (x0 x1 x2 x3 x4 : V)
    (h0 : HasAtom (p0.symbol:V) (codeModel (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))) p0.key))
    (h1 : HasAtom (p1.symbol:V) (codeModel (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))) p1.key))
    (h2 : HasAtom (p2.symbol:V) (codeModel (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))) p2.key))
    (h3 : HasAtom (p3.symbol:V) (codeModel (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))) p3.key))
    (h4 : HasAtom (p4.symbol:V) (codeModel (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))) p4.key))
    (h5 : HasAtom (p5.symbol:V) (codeModel (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))) p5.key))
    (hidx : ruleAt ruleList idx = some (rule 5 [p0, p1, p2, p3, p4, p5] output)) :
    HasAtom (output.symbol:V) (codeModel (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))) output.key) := by
  let σ : Nat→V := (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))))
  let a0 : V×V := ((p0.symbol:V),codeModel σ p0.key)
  let a1 : V×V := ((p1.symbol:V),codeModel σ p1.key)
  let a2 : V×V := ((p2.symbol:V),codeModel σ p2.key)
  let a3 : V×V := ((p3.symbol:V),codeModel σ p3.key)
  let a4 : V×V := ((p4.symbol:V),codeModel σ p4.key)
  let a5 : V×V := ((p5.symbol:V),codeModel σ p5.key)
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
  let cells : List (Nat×V) := [(0,(idx:V)), (1,(output.symbol:V)), (2,codeModel σ output.key), (bindColumn 0,x0), (bindColumn 1,x1), (bindColumn 2,x2), (bindColumn 3,x3), (bindColumn 4,x4), (premColumn 0,j0), (premColumn 1,j1), (premColumn 2,j2), (premColumn 3,j3), (premColumn 4,j4), (premColumn 5,j5)]
  let g := overlayMany cells
  refine finishRow a b K hp g (overlayManyDefinable cells) idx output.symbol _ _ hidx ?_ ?_ ?_ ?_
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [rule,quantify,localClause,g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ,hj0,hs0,hv0,hj1,hs1,hv1,hj2,hs2,hv2,hj3,hs3,hv3,hj4,hs4,hv4,hj5,hs5,hv5]

theorem actualSevenFive (idx : Nat) (p0 p1 p2 p3 p4 p5 p6 output : Atom) (x0 x1 x2 x3 x4 : V)
    (h0 : HasAtom (p0.symbol:V) (codeModel (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))) p0.key))
    (h1 : HasAtom (p1.symbol:V) (codeModel (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))) p1.key))
    (h2 : HasAtom (p2.symbol:V) (codeModel (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))) p2.key))
    (h3 : HasAtom (p3.symbol:V) (codeModel (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))) p3.key))
    (h4 : HasAtom (p4.symbol:V) (codeModel (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))) p4.key))
    (h5 : HasAtom (p5.symbol:V) (codeModel (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))) p5.key))
    (h6 : HasAtom (p6.symbol:V) (codeModel (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))) p6.key))
    (hidx : ruleAt ruleList idx = some (rule 5 [p0, p1, p2, p3, p4, p5, p6] output)) :
    HasAtom (output.symbol:V) (codeModel (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))) output.key) := by
  let σ : Nat→V := (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))))
  let a0 : V×V := ((p0.symbol:V),codeModel σ p0.key)
  let a1 : V×V := ((p1.symbol:V),codeModel σ p1.key)
  let a2 : V×V := ((p2.symbol:V),codeModel σ p2.key)
  let a3 : V×V := ((p3.symbol:V),codeModel σ p3.key)
  let a4 : V×V := ((p4.symbol:V),codeModel σ p4.key)
  let a5 : V×V := ((p5.symbol:V),codeModel σ p5.key)
  let a6 : V×V := ((p6.symbol:V),codeModel σ p6.key)
  obtain ⟨a,b,K,hp,hs⟩ := sharedPrefix [a0, a1, a2, a3, a4, a5, a6] (by
    intro z hz; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
  obtain ⟨j0,hj0,hs0,hv0⟩ := hs a0 (by simp)
  obtain ⟨j1,hj1,hs1,hv1⟩ := hs a1 (by simp)
  obtain ⟨j2,hj2,hs2,hv2⟩ := hs a2 (by simp)
  obtain ⟨j3,hj3,hs3,hv3⟩ := hs a3 (by simp)
  obtain ⟨j4,hj4,hs4,hv4⟩ := hs a4 (by simp)
  obtain ⟨j5,hj5,hs5,hv5⟩ := hs a5 (by simp)
  obtain ⟨j6,hj6,hs6,hv6⟩ := hs a6 (by simp)
  dsimp [a0, a1, a2, a3, a4, a5, a6] at hs0 hv0 hs1 hv1 hs2 hv2 hs3 hv3 hs4 hv4 hs5 hv5 hs6 hv6
  let cells : List (Nat×V) := [(0,(idx:V)), (1,(output.symbol:V)), (2,codeModel σ output.key), (bindColumn 0,x0), (bindColumn 1,x1), (bindColumn 2,x2), (bindColumn 3,x3), (bindColumn 4,x4), (premColumn 0,j0), (premColumn 1,j1), (premColumn 2,j2), (premColumn 3,j3), (premColumn 4,j4), (premColumn 5,j5), (premColumn 6,j6)]
  let g := overlayMany cells
  refine finishRow a b K hp g (overlayManyDefinable cells) idx output.symbol _ _ hidx ?_ ?_ ?_ ?_
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [rule,quantify,localClause,g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ,hj0,hs0,hv0,hj1,hs1,hv1,hj2,hs2,hv2,hj3,hs3,hv3,hj4,hs4,hv4,hj5,hs5,hv5,hj6,hs6,hv6]

end PeanisBridge.TraceActualAtoms
