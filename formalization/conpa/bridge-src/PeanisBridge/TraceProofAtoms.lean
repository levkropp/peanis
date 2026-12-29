import PeanisBridge.TraceGenEmpty

namespace PeanisBridge.TraceProofAtoms
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceModelRepack PeanisBridge.TraceModelRelation PeanisBridge.TraceRowPreserve
open PeanisBridge.TraceRowAssembler PeanisBridge.TraceHasAtom PeanisBridge.TraceSyntaxRules PeanisBridge.TraceSharedPrefix PeanisBridge.TraceMultiPremise PeanisBridge.TraceManyPremise
open PeanisBridge.TraceGenEmpty PeanisBridge.TracePAFormula PeanisBridge.TraceFormulaScopeRules PeanisBridge.InverseTermCode
open Peanis.Self.FirstOrderTrace Peanis.Self.Symbolic
open Peanis.Self (Code Atom Clause)
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem actualSixThree (idx : Nat) (p0 p1 p2 p3 p4 p5 output : Atom) (x0 x1 x2 : V)
    (h0 : HasAtom (p0.symbol:V) (codeModel (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))) p0.key))
    (h1 : HasAtom (p1.symbol:V) (codeModel (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))) p1.key))
    (h2 : HasAtom (p2.symbol:V) (codeModel (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))) p2.key))
    (h3 : HasAtom (p3.symbol:V) (codeModel (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))) p3.key))
    (h4 : HasAtom (p4.symbol:V) (codeModel (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))) p4.key))
    (h5 : HasAtom (p5.symbol:V) (codeModel (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))) p5.key))
    (hidx : ruleAt ruleList idx = some (rule 3 [p0, p1, p2, p3, p4, p5] output)) :
    HasAtom (output.symbol:V) (codeModel (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))) output.key) := by
  let σ : Nat→V := (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))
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
  let cells : List (Nat×V) := [(0,(idx:V)), (1,(output.symbol:V)), (2,codeModel σ output.key), (bindColumn 0,x0), (bindColumn 1,x1), (bindColumn 2,x2), (premColumn 0,j0), (premColumn 1,j1), (premColumn 2,j2), (premColumn 3,j3), (premColumn 4,j4), (premColumn 5,j5)]
  let g := overlayMany cells
  refine finishRow a b K hp g (overlayManyDefinable cells) idx output.symbol _ _ hidx ?_ ?_ ?_ ?_
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [rule,quantify,localClause,g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ,hj0,hs0,hv0,hj1,hs1,hv1,hj2,hs2,hv2,hj3,hs3,hv3,hj4,hs4,hv4,hj5,hs5,hv5]

theorem actualSevenFour (idx : Nat) (p0 p1 p2 p3 p4 p5 p6 output : Atom) (x0 x1 x2 x3 : V)
    (h0 : HasAtom (p0.symbol:V) (codeModel (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))) p0.key))
    (h1 : HasAtom (p1.symbol:V) (codeModel (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))) p1.key))
    (h2 : HasAtom (p2.symbol:V) (codeModel (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))) p2.key))
    (h3 : HasAtom (p3.symbol:V) (codeModel (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))) p3.key))
    (h4 : HasAtom (p4.symbol:V) (codeModel (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))) p4.key))
    (h5 : HasAtom (p5.symbol:V) (codeModel (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))) p5.key))
    (h6 : HasAtom (p6.symbol:V) (codeModel (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))) p6.key))
    (hidx : ruleAt ruleList idx = some (rule 4 [p0, p1, p2, p3, p4, p5, p6] output)) :
    HasAtom (output.symbol:V) (codeModel (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))) output.key) := by
  let σ : Nat→V := (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))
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
  let cells : List (Nat×V) := [(0,(idx:V)), (1,(output.symbol:V)), (2,codeModel σ output.key), (bindColumn 0,x0), (bindColumn 1,x1), (bindColumn 2,x2), (bindColumn 3,x3), (premColumn 0,j0), (premColumn 1,j1), (premColumn 2,j2), (premColumn 3,j3), (premColumn 4,j4), (premColumn 5,j5), (premColumn 6,j6)]
  let g := overlayMany cells
  refine finishRow a b K hp g (overlayManyDefinable cells) idx output.symbol _ _ hidx ?_ ?_ ?_ ?_
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [rule,quantify,localClause,g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ,hj0,hs0,hv0,hj1,hs1,hv1,hj2,hs2,hv2,hj3,hs3,hv3,hj4,hs4,hv4,hj5,hs5,hv5,hj6,hs6,hv6]


theorem acceptClosedTrace {p d : V} (h : PAEmptyValid p d) (hs : Scoped 0 0 p) :
    HasAtom 27 (forkV (forkV 0 p) d) := by
  have ha := actualSixThree 126 (r_isM (.slot 2)) (r_isF (.slot 1)) (r_isD (.slot 0))
    (r_scopeF p_zeroN p_zeroN (.slot 1)) (r_perm (.slot 2) (.slot 1)) (r_checks (.slot 2) p_nil (.slot 1) (.slot 0))
    (r_accepts (.slot 2) (.slot 1) (.slot 0)) (0:V) p d
    (by simpa [r_isM,Peanis.Self.Atom.key,codeModel,Peanis.push] using (paMode (V:=V)))
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using h.1.1)
    (by simpa [r_isD,Peanis.Self.Atom.key,codeModel,Peanis.push] using h.2.1)
    (by simpa [r_scopeF,p_zeroN,ScopeF,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hs.2)
    (by simpa [r_perm,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h.1.2.2)
    (by simpa [PAEmptyChecks,r_checks,p_nil,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h.2.2) (by rfl)
  simpa [r_accepts,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using ha
/-- Acceptance in the literal final Horn rule yields exactly the existing
arithmetic trace predicate, in arbitrary Sigma-one models. -/
theorem acceptClosedTraceRel {p d : V} (h : PAEmptyValid p d) (hs : Scoped 0 0 p) :
    ∃ a b k : V, traceRel 0 p d a b k := by
  obtain ⟨a,b,K,j,hj,hr,h₁,h₂⟩ := acceptClosedTrace h hs
  refine ⟨a,b,j,?_⟩
  unfold traceRel
  refine ⟨?_,?_⟩
  · intro i hi
    exact hr i (lt_of_lt_of_le hi (Arithmetic.lt_iff_succ_le.mp hj))
  · unfold atomRel cellRel
    refine ⟨27,?_,forkV (forkV 0 p) d,?_,?_,?_⟩
    · apply (betaRead_graph _ _ _ _).mpr
      simpa using h₁
    · apply (betaRead_graph _ _ _ _).mpr
      simpa using h₂
    · rfl
    · simp [Peanis.Self.question,r_accepts,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV]
end PeanisBridge.TraceProofAtoms
