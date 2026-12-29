import PeanisBridge.TraceProofAtoms
namespace PeanisBridge.TraceLogicalProof
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceModelRepack PeanisBridge.TraceModelRelation PeanisBridge.TraceRowPreserve
open PeanisBridge.TraceRowAssembler PeanisBridge.TraceHasAtom PeanisBridge.TraceSyntaxRules PeanisBridge.TraceSharedPrefix PeanisBridge.TraceMultiPremise PeanisBridge.TraceManyPremise
open PeanisBridge.TraceGenEmpty PeanisBridge.TracePAFormula PeanisBridge.TraceFormulaScopeRules PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode PeanisBridge.TraceActualAtoms PeanisBridge.TraceProofAtoms
open Peanis.Self.FirstOrderTrace Peanis.Self.Symbolic
open Peanis.Self (Code Atom Clause)
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem actualFiveFour (idx : Nat) (p0 p1 p2 p3 p4 output : Atom) (x0 x1 x2 x3 : V)
    (h0 : HasAtom (p0.symbol:V) (codeModel (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))) p0.key))
    (h1 : HasAtom (p1.symbol:V) (codeModel (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))) p1.key))
    (h2 : HasAtom (p2.symbol:V) (codeModel (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))) p2.key))
    (h3 : HasAtom (p3.symbol:V) (codeModel (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))) p3.key))
    (h4 : HasAtom (p4.symbol:V) (codeModel (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))) p4.key))
    (hidx : ruleAt ruleList idx = some (rule 4 [p0, p1, p2, p3, p4] output)) :
    HasAtom (output.symbol:V) (codeModel (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))) output.key) := by
  let σ : Nat→V := (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))
  let a0 : V×V := ((p0.symbol:V),codeModel σ p0.key)
  let a1 : V×V := ((p1.symbol:V),codeModel σ p1.key)
  let a2 : V×V := ((p2.symbol:V),codeModel σ p2.key)
  let a3 : V×V := ((p3.symbol:V),codeModel σ p3.key)
  let a4 : V×V := ((p4.symbol:V),codeModel σ p4.key)
  obtain ⟨a,b,K,hp,hs⟩ := sharedPrefix [a0, a1, a2, a3, a4] (by
    intro z hz; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption)
  obtain ⟨j0,hj0,hs0,hv0⟩ := hs a0 (by simp)
  obtain ⟨j1,hj1,hs1,hv1⟩ := hs a1 (by simp)
  obtain ⟨j2,hj2,hs2,hv2⟩ := hs a2 (by simp)
  obtain ⟨j3,hj3,hs3,hv3⟩ := hs a3 (by simp)
  obtain ⟨j4,hj4,hs4,hv4⟩ := hs a4 (by simp)
  dsimp [a0, a1, a2, a3, a4] at hs0 hv0 hs1 hv1 hs2 hv2 hs3 hv3 hs4 hv4
  let cells : List (Nat×V) := [(0,(idx:V)), (1,(output.symbol:V)), (2,codeModel σ output.key), (bindColumn 0,x0), (bindColumn 1,x1), (bindColumn 2,x2), (bindColumn 3,x3), (premColumn 0,j0), (premColumn 1,j1), (premColumn 2,j2), (premColumn 3,j3), (premColumn 4,j4)]
  let g := overlayMany cells
  refine finishRow a b K hp g (overlayManyDefinable cells) idx output.symbol _ _ hidx ?_ ?_ ?_ ?_
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [rule,quantify,localClause,g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ,hj0,hs0,hv0,hj1,hs1,hv1,hj2,hs2,hv2,hj3,hs3,hv3,hj4,hs4,hv4]

theorem actualNineSix (idx : Nat) (p0 p1 p2 p3 p4 p5 p6 p7 p8 output : Atom) (x0 x1 x2 x3 x4 x5 : V)
    (h0 : HasAtom (p0.symbol:V) (codeModel (Peanis.push x5 (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))))) p0.key))
    (h1 : HasAtom (p1.symbol:V) (codeModel (Peanis.push x5 (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))))) p1.key))
    (h2 : HasAtom (p2.symbol:V) (codeModel (Peanis.push x5 (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))))) p2.key))
    (h3 : HasAtom (p3.symbol:V) (codeModel (Peanis.push x5 (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))))) p3.key))
    (h4 : HasAtom (p4.symbol:V) (codeModel (Peanis.push x5 (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))))) p4.key))
    (h5 : HasAtom (p5.symbol:V) (codeModel (Peanis.push x5 (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))))) p5.key))
    (h6 : HasAtom (p6.symbol:V) (codeModel (Peanis.push x5 (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))))) p6.key))
    (h7 : HasAtom (p7.symbol:V) (codeModel (Peanis.push x5 (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))))) p7.key))
    (h8 : HasAtom (p8.symbol:V) (codeModel (Peanis.push x5 (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))))) p8.key))
    (hidx : ruleAt ruleList idx = some (rule 6 [p0, p1, p2, p3, p4, p5, p6, p7, p8] output)) :
    HasAtom (output.symbol:V) (codeModel (Peanis.push x5 (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))))) output.key) := by
  let σ : Nat→V := (Peanis.push x5 (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))))
  let a0 : V×V := ((p0.symbol:V),codeModel σ p0.key)
  let a1 : V×V := ((p1.symbol:V),codeModel σ p1.key)
  let a2 : V×V := ((p2.symbol:V),codeModel σ p2.key)
  let a3 : V×V := ((p3.symbol:V),codeModel σ p3.key)
  let a4 : V×V := ((p4.symbol:V),codeModel σ p4.key)
  let a5 : V×V := ((p5.symbol:V),codeModel σ p5.key)
  let a6 : V×V := ((p6.symbol:V),codeModel σ p6.key)
  let a7 : V×V := ((p7.symbol:V),codeModel σ p7.key)
  let a8 : V×V := ((p8.symbol:V),codeModel σ p8.key)
  obtain ⟨a,b,K,hp,hs⟩ := sharedPrefix [a0, a1, a2, a3, a4, a5, a6, a7, a8] (by
    intro z hz; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
  obtain ⟨j0,hj0,hs0,hv0⟩ := hs a0 (by simp)
  obtain ⟨j1,hj1,hs1,hv1⟩ := hs a1 (by simp)
  obtain ⟨j2,hj2,hs2,hv2⟩ := hs a2 (by simp)
  obtain ⟨j3,hj3,hs3,hv3⟩ := hs a3 (by simp)
  obtain ⟨j4,hj4,hs4,hv4⟩ := hs a4 (by simp)
  obtain ⟨j5,hj5,hs5,hv5⟩ := hs a5 (by simp)
  obtain ⟨j6,hj6,hs6,hv6⟩ := hs a6 (by simp)
  obtain ⟨j7,hj7,hs7,hv7⟩ := hs a7 (by simp)
  obtain ⟨j8,hj8,hs8,hv8⟩ := hs a8 (by simp)
  dsimp [a0, a1, a2, a3, a4, a5, a6, a7, a8] at hs0 hv0 hs1 hv1 hs2 hv2 hs3 hv3 hs4 hv4 hs5 hv5 hs6 hv6 hs7 hv7 hs8 hv8
  let cells : List (Nat×V) := [(0,(idx:V)), (1,(output.symbol:V)), (2,codeModel σ output.key), (bindColumn 0,x0), (bindColumn 1,x1), (bindColumn 2,x2), (bindColumn 3,x3), (bindColumn 4,x4), (bindColumn 5,x5), (premColumn 0,j0), (premColumn 1,j1), (premColumn 2,j2), (premColumn 3,j3), (premColumn 4,j4), (premColumn 5,j5), (premColumn 6,j6), (premColumn 7,j7), (premColumn 8,j8)]
  let g := overlayMany cells
  refine finishRow a b K hp g (overlayManyDefinable cells) idx output.symbol _ _ hidx ?_ ?_ ?_ ?_
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [rule,quantify,localClause,g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ,hj0,hs0,hv0,hj1,hs1,hv1,hj2,hs2,hv2,hj3,hs3,hv3,hj4,hs4,hv4,hj5,hs5,hv5,hj6,hs6,hv6,hj7,hs7,hv7,hj8,hs8,hv8]

def ctxCons (p g : V) : V := forkV 1 (forkV p g)
def PAContextChecks (g p d : V) : Prop := HasAtom 26 (forkV (forkV 0 g) (forkV p d))

theorem ctxConsSort {g p : V} (hg : HasAtom 6 g) (hp : HasAtom 3 p) : HasAtom 6 (ctxCons p g) := by
  have h := actualBinary 36 (r_isF (.slot 1)) (r_isG (.slot 0))
    (r_isG (p_cons (.slot 1) (.slot 0))) p g
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using hp)
    (by simpa [r_isG,Peanis.Self.Atom.key,codeModel,Peanis.push] using hg) (by rfl)
  simpa [ctxCons,r_isG,p_cons,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem contextHead {g p : V} (hg : HasAtom 6 g) (hp : HasAtom 3 p) : HasAtom 18 (forkV p (ctxCons p g)) := by
  have h := actualBinary 99 (r_isF (.slot 1)) (r_isG (.slot 0))
    (r_member (.slot 1) (p_cons (.slot 1) (.slot 0))) p g
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using hp)
    (by simpa [r_isG,Peanis.Self.Atom.key,codeModel,Peanis.push] using hg) (by rfl)
  simpa [ctxCons,r_member,p_cons,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem contextTail {g p q : V} (hg : HasAtom 6 g) (hp : HasAtom 3 p) (hq : HasAtom 3 q)
    (hm : HasAtom 18 (forkV p g)) : HasAtom 18 (forkV p (ctxCons q g)) := by
  have h := actualFourThree 100 (r_isF (.slot 2)) (r_isF (.slot 1)) (r_isG (.slot 0)) (r_member (.slot 2) (.slot 0))
    (r_member (.slot 2) (p_cons (.slot 1) (.slot 0))) p q g
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using hp)
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using hq)
    (by simpa [r_isG,Peanis.Self.Atom.key,codeModel,Peanis.push] using hg)
    (by simpa [r_member,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hm) (by rfl)
  simpa [ctxCons,r_member,p_cons,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem paHyp {g p : V} (hg : HasAtom 6 g) (hp : HasAtom 3 p) (hm : HasAtom 18 (forkV p g)) :
    PAContextChecks g p (forkV 1 0) := by
  have h := actualFourThree 108 (r_isM (.slot 2)) (r_isG (.slot 1)) (r_isF (.slot 0)) (r_member (.slot 0) (.slot 1))
    (r_checks (.slot 2) (.slot 1) (.slot 0) p_hyp) (0:V) g p
    (by simpa [r_isM,Peanis.Self.Atom.key,codeModel,Peanis.push] using (paMode (V:=V)))
    (by simpa [r_isG,Peanis.Self.Atom.key,codeModel,Peanis.push] using hg)
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using hp)
    (by simpa [r_member,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hm) (by rfl)
  simpa [PAContextChecks,r_checks,p_hyp,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h


theorem proofHypSort : HasAtom (5:V) (forkV 1 0) := by
  have h := actualNullary (V:=V) 23 (r_isD p_hyp) (by rfl)
  simpa [r_isD,p_hyp,Peanis.Self.Atom.key,codeModel,forkV] using h

theorem introSort {d : V} (hd : HasAtom 5 d) : HasAtom 5 (forkV 3 d) := by
  have h := actualUnary 25 (r_isD (.slot 0)) (r_isD (p_intro (.slot 0))) d
    (by simpa [r_isD,Peanis.Self.Atom.key,codeModel,Peanis.push] using hd) (by rfl)
  simpa [r_isD,p_intro,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem dneSort {d : V} (hd : HasAtom 5 d) : HasAtom 5 (forkV 5 d) := by
  have h := actualUnary 27 (r_isD (.slot 0)) (r_isD (p_dne (.slot 0))) d
    (by simpa [r_isD,Peanis.Self.Atom.key,codeModel,Peanis.push] using hd) (by rfl)
  simpa [r_isD,p_dne,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

def proofApp (p d e : V) : V := forkV 4 (forkV (forkV p d) e)

theorem paIntro {g p q d : V} (hg : HasAtom 6 g) (hp : PAForm p) (hq : HasAtom 3 q) (hd : HasAtom 5 d)
    (hc : PAContextChecks (ctxCons p g) q d) : PAContextChecks g (impCode p q) (forkV 3 d) := by
  have h := actualSevenFive 110 (r_isM (.slot 4)) (r_isG (.slot 3)) (r_isF (.slot 2)) (r_isF (.slot 1)) (r_isD (.slot 0))
    (r_perm (.slot 4) (.slot 2)) (r_checks (.slot 4) (p_cons (.slot 2) (.slot 3)) (.slot 1) (.slot 0))
    (r_checks (.slot 4) (.slot 3) (p_imp (.slot 2) (.slot 1)) (p_intro (.slot 0))) (0:V) g p q d
    (by simpa [r_isM,Peanis.Self.Atom.key,codeModel,Peanis.push] using (paMode (V:=V)))
    (by simpa [r_isG,Peanis.Self.Atom.key,codeModel,Peanis.push] using hg)
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using hp.1)
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using hq)
    (by simpa [r_isD,Peanis.Self.Atom.key,codeModel,Peanis.push] using hd)
    (by simpa [r_perm,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hp.2.2)
    (by simpa [PAContextChecks,ctxCons,p_cons,r_checks,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hc) (by rfl)
  simpa [PAContextChecks,impCode,r_checks,p_imp,p_intro,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem paDne {g p d : V} (hg : HasAtom 6 g) (hp : HasAtom 3 p) (hd : HasAtom 5 d)
    (hc : PAContextChecks g (negCode (negCode p)) d) : PAContextChecks g p (forkV 5 d) := by
  have h := actualFiveFour 112 (r_isM (.slot 3)) (r_isG (.slot 2)) (r_isF (.slot 1)) (r_isD (.slot 0))
    (r_checks (.slot 3) (.slot 2) (p_imp (p_imp (.slot 1) p_bot) p_bot) (.slot 0))
    (r_checks (.slot 3) (.slot 2) (.slot 1) (p_dne (.slot 0))) (0:V) g p d
    (by simpa [r_isM,Peanis.Self.Atom.key,codeModel,Peanis.push] using (paMode (V:=V)))
    (by simpa [r_isG,Peanis.Self.Atom.key,codeModel,Peanis.push] using hg)
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using hp)
    (by simpa [r_isD,Peanis.Self.Atom.key,codeModel,Peanis.push] using hd)
    (by simpa [PAContextChecks,negCode,impCode,p_imp,p_bot,r_checks,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hc) (by rfl)
  simpa [PAContextChecks,r_checks,p_dne,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem paApp {g p q d e : V} (hg : HasAtom 6 g) (hp : PAForm p) (hq : HasAtom 3 q) (hd : HasAtom 5 d) (he : HasAtom 5 e)
    (hc : PAContextChecks g (impCode p q) d) (hce : PAContextChecks g p e) : PAContextChecks g q (proofApp p d e) := by
  have h := actualNineSix 111 (r_isM (.slot 5)) (r_isG (.slot 4)) (r_isF (.slot 3)) (r_isF (.slot 2)) (r_isD (.slot 1)) (r_isD (.slot 0))
    (r_perm (.slot 5) (.slot 2)) (r_checks (.slot 5) (.slot 4) (p_imp (.slot 2) (.slot 3)) (.slot 1))
    (r_checks (.slot 5) (.slot 4) (.slot 2) (.slot 0))
    (r_checks (.slot 5) (.slot 4) (.slot 3) (p_app (.slot 2) (.slot 1) (.slot 0))) (0:V) g q p d e
    (by simpa [r_isM,Peanis.Self.Atom.key,codeModel,Peanis.push] using (paMode (V:=V)))
    (by simpa [r_isG,Peanis.Self.Atom.key,codeModel,Peanis.push] using hg)
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using hq)
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using hp.1)
    (by simpa [r_isD,Peanis.Self.Atom.key,codeModel,Peanis.push] using hd)
    (by simpa [r_isD,Peanis.Self.Atom.key,codeModel,Peanis.push] using he)
    (by simpa [r_perm,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hp.2.2)
    (by simpa [PAContextChecks,impCode,p_imp,r_checks,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hc)
    (by simpa [PAContextChecks,r_checks,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hce) (by rfl)
  simpa [PAContextChecks,proofApp,r_checks,p_app,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

end PeanisBridge.TraceLogicalProof
