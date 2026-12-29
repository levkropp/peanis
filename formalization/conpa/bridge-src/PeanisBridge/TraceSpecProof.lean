import PeanisBridge.TraceLogicalProof
namespace PeanisBridge.TraceSpecProof
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceModelRepack PeanisBridge.TraceModelRelation PeanisBridge.TraceRowPreserve
open PeanisBridge.TraceRowAssembler PeanisBridge.TraceHasAtom PeanisBridge.TraceSyntaxRules PeanisBridge.TraceSharedPrefix PeanisBridge.TraceMultiPremise PeanisBridge.TraceManyPremise
open PeanisBridge.TraceGenEmpty PeanisBridge.TracePAFormula PeanisBridge.TraceFormulaScopeRules PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode PeanisBridge.TraceActualAtoms PeanisBridge.TraceProofAtoms
open PeanisBridge.TraceLogicalProof PeanisBridge.TraceFormulaSubRules
open Peanis.Self.FirstOrderTrace Peanis.Self.Symbolic
open Peanis.Self (Code Atom Clause)
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem actualThreeThree (idx : Nat) (p0 p1 p2 output : Atom) (x0 x1 x2 : V)
    (h0 : HasAtom (p0.symbol:V) (codeModel (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))) p0.key))
    (h1 : HasAtom (p1.symbol:V) (codeModel (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))) p1.key))
    (h2 : HasAtom (p2.symbol:V) (codeModel (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))) p2.key))
    (hidx : ruleAt ruleList idx = some (rule 3 [p0, p1, p2] output)) :
    HasAtom (output.symbol:V) (codeModel (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))) output.key) := by
  let σ : Nat→V := (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))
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
  let cells : List (Nat×V) := [(0,(idx:V)), (1,(output.symbol:V)), (2,codeModel σ output.key), (bindColumn 0,x0), (bindColumn 1,x1), (bindColumn 2,x2), (premColumn 0,j0), (premColumn 1,j1), (premColumn 2,j2)]
  let g := overlayMany cells
  refine finishRow a b K hp g (overlayManyDefinable cells) idx output.symbol _ _ hidx ?_ ?_ ?_ ?_
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [rule,quantify,localClause,g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ,hj0,hs0,hv0,hj1,hs1,hv1,hj2,hs2,hv2]

theorem actualFourteenNine (idx : Nat) (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 output : Atom) (x0 x1 x2 x3 x4 x5 x6 x7 x8 : V)
    (h0 : HasAtom (p0.symbol:V) (codeModel (Peanis.push x8 (Peanis.push x7 (Peanis.push x6 (Peanis.push x5 (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))))))) p0.key))
    (h1 : HasAtom (p1.symbol:V) (codeModel (Peanis.push x8 (Peanis.push x7 (Peanis.push x6 (Peanis.push x5 (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))))))) p1.key))
    (h2 : HasAtom (p2.symbol:V) (codeModel (Peanis.push x8 (Peanis.push x7 (Peanis.push x6 (Peanis.push x5 (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))))))) p2.key))
    (h3 : HasAtom (p3.symbol:V) (codeModel (Peanis.push x8 (Peanis.push x7 (Peanis.push x6 (Peanis.push x5 (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))))))) p3.key))
    (h4 : HasAtom (p4.symbol:V) (codeModel (Peanis.push x8 (Peanis.push x7 (Peanis.push x6 (Peanis.push x5 (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))))))) p4.key))
    (h5 : HasAtom (p5.symbol:V) (codeModel (Peanis.push x8 (Peanis.push x7 (Peanis.push x6 (Peanis.push x5 (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))))))) p5.key))
    (h6 : HasAtom (p6.symbol:V) (codeModel (Peanis.push x8 (Peanis.push x7 (Peanis.push x6 (Peanis.push x5 (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))))))) p6.key))
    (h7 : HasAtom (p7.symbol:V) (codeModel (Peanis.push x8 (Peanis.push x7 (Peanis.push x6 (Peanis.push x5 (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))))))) p7.key))
    (h8 : HasAtom (p8.symbol:V) (codeModel (Peanis.push x8 (Peanis.push x7 (Peanis.push x6 (Peanis.push x5 (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))))))) p8.key))
    (h9 : HasAtom (p9.symbol:V) (codeModel (Peanis.push x8 (Peanis.push x7 (Peanis.push x6 (Peanis.push x5 (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))))))) p9.key))
    (h10 : HasAtom (p10.symbol:V) (codeModel (Peanis.push x8 (Peanis.push x7 (Peanis.push x6 (Peanis.push x5 (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))))))) p10.key))
    (h11 : HasAtom (p11.symbol:V) (codeModel (Peanis.push x8 (Peanis.push x7 (Peanis.push x6 (Peanis.push x5 (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))))))) p11.key))
    (h12 : HasAtom (p12.symbol:V) (codeModel (Peanis.push x8 (Peanis.push x7 (Peanis.push x6 (Peanis.push x5 (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))))))) p12.key))
    (h13 : HasAtom (p13.symbol:V) (codeModel (Peanis.push x8 (Peanis.push x7 (Peanis.push x6 (Peanis.push x5 (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))))))) p13.key))
    (hidx : ruleAt ruleList idx = some (rule 9 [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13] output)) :
    HasAtom (output.symbol:V) (codeModel (Peanis.push x8 (Peanis.push x7 (Peanis.push x6 (Peanis.push x5 (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))))))) output.key) := by
  let σ : Nat→V := (Peanis.push x8 (Peanis.push x7 (Peanis.push x6 (Peanis.push x5 (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))))))))
  let a0 : V×V := ((p0.symbol:V),codeModel σ p0.key)
  let a1 : V×V := ((p1.symbol:V),codeModel σ p1.key)
  let a2 : V×V := ((p2.symbol:V),codeModel σ p2.key)
  let a3 : V×V := ((p3.symbol:V),codeModel σ p3.key)
  let a4 : V×V := ((p4.symbol:V),codeModel σ p4.key)
  let a5 : V×V := ((p5.symbol:V),codeModel σ p5.key)
  let a6 : V×V := ((p6.symbol:V),codeModel σ p6.key)
  let a7 : V×V := ((p7.symbol:V),codeModel σ p7.key)
  let a8 : V×V := ((p8.symbol:V),codeModel σ p8.key)
  let a9 : V×V := ((p9.symbol:V),codeModel σ p9.key)
  let a10 : V×V := ((p10.symbol:V),codeModel σ p10.key)
  let a11 : V×V := ((p11.symbol:V),codeModel σ p11.key)
  let a12 : V×V := ((p12.symbol:V),codeModel σ p12.key)
  let a13 : V×V := ((p13.symbol:V),codeModel σ p13.key)
  obtain ⟨a,b,K,hp,hs⟩ := sharedPrefix [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] (by
    intro z hz; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
  obtain ⟨j0,hj0,hs0,hv0⟩ := hs a0 (by simp)
  obtain ⟨j1,hj1,hs1,hv1⟩ := hs a1 (by simp)
  obtain ⟨j2,hj2,hs2,hv2⟩ := hs a2 (by simp)
  obtain ⟨j3,hj3,hs3,hv3⟩ := hs a3 (by simp)
  obtain ⟨j4,hj4,hs4,hv4⟩ := hs a4 (by simp)
  obtain ⟨j5,hj5,hs5,hv5⟩ := hs a5 (by simp)
  obtain ⟨j6,hj6,hs6,hv6⟩ := hs a6 (by simp)
  obtain ⟨j7,hj7,hs7,hv7⟩ := hs a7 (by simp)
  obtain ⟨j8,hj8,hs8,hv8⟩ := hs a8 (by simp)
  obtain ⟨j9,hj9,hs9,hv9⟩ := hs a9 (by simp)
  obtain ⟨j10,hj10,hs10,hv10⟩ := hs a10 (by simp)
  obtain ⟨j11,hj11,hs11,hv11⟩ := hs a11 (by simp)
  obtain ⟨j12,hj12,hs12,hv12⟩ := hs a12 (by simp)
  obtain ⟨j13,hj13,hs13,hv13⟩ := hs a13 (by simp)
  dsimp [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] at hs0 hv0 hs1 hv1 hs2 hv2 hs3 hv3 hs4 hv4 hs5 hv5 hs6 hv6 hs7 hv7 hs8 hv8 hs9 hv9 hs10 hv10 hs11 hv11 hs12 hv12 hs13 hv13
  let cells : List (Nat×V) := [(0,(idx:V)), (1,(output.symbol:V)), (2,codeModel σ output.key), (bindColumn 0,x0), (bindColumn 1,x1), (bindColumn 2,x2), (bindColumn 3,x3), (bindColumn 4,x4), (bindColumn 5,x5), (bindColumn 6,x6), (bindColumn 7,x7), (bindColumn 8,x8), (premColumn 0,j0), (premColumn 1,j1), (premColumn 2,j2), (premColumn 3,j3), (premColumn 4,j4), (premColumn 5,j5), (premColumn 6,j6), (premColumn 7,j7), (premColumn 8,j8), (premColumn 9,j9), (premColumn 10,j10), (premColumn 11,j11), (premColumn 12,j12), (premColumn 13,j13)]
  let g := overlayMany cells
  refine finishRow a b K hp g (overlayManyDefinable cells) idx output.symbol _ _ hidx ?_ ?_ ?_ ?_
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [rule,quantify,localClause,g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ,hj0,hs0,hv0,hj1,hs1,hv1,hj2,hs2,hv2,hj3,hs3,hv3,hj4,hs4,hv4,hj5,hs5,hv5,hj6,hs6,hv6,hj7,hs7,hv7,hj8,hs8,hv8,hj9,hs9,hv9,hj10,hs10,hv10,hj11,hs11,hv11,hj12,hs12,hv12,hj13,hs13,hv13]

theorem appSort {p d e : V} (hp : HasAtom 3 p) (hd : HasAtom 5 d) (he : HasAtom 5 e) : HasAtom 5 (proofApp p d e) := by
  have h := actualThreeThree 26 (r_isF (.slot 2)) (r_isD (.slot 1)) (r_isD (.slot 0))
    (r_isD (p_app (.slot 2) (.slot 1) (.slot 0))) p d e
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using hp)
    (by simpa [r_isD,Peanis.Self.Atom.key,codeModel,Peanis.push] using hd)
    (by simpa [r_isD,Peanis.Self.Atom.key,codeModel,Peanis.push] using he) (by rfl)
  simpa [proofApp,r_isD,p_app,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

def proofSpec (p t d : V) : V := forkV 8 (forkV (forkV p t) d)

theorem specSort {p t d : V} (hp : HasAtom 3 p) (ht : HasAtom 2 t) (hd : HasAtom 5 d) : HasAtom 5 (proofSpec p t d) := by
  have h := actualThreeThree 30 (r_isF (.slot 2)) (r_isT (.slot 1)) (r_isD (.slot 0))
    (r_isD (p_specN (.slot 2) (.slot 1) (.slot 0))) p t d
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using hp)
    (by simpa [r_isT,Peanis.Self.Atom.key,codeModel,Peanis.push] using ht)
    (by simpa [r_isD,Peanis.Self.Atom.key,codeModel,Peanis.push] using hd) (by rfl)
  simpa [proofSpec,r_isD,p_specN,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem paSpec {g p q t d : V} (hg : HasAtom 6 g) (hp : PAForm p) (ht : HasAtom 2 t) (hd : HasAtom 5 d)
    (hs : FSub (forkV 2 t) p q) (hc : PAContextChecks g (forkV 4 p) d) : PAContextChecks g q (proofSpec p t d) := by
  have h := actualNineSix 115 (r_isM (.slot 5)) (r_isG (.slot 4)) (r_isF (.slot 3)) (r_isF (.slot 2)) (r_isT (.slot 1)) (r_isD (.slot 0))
    (r_perm (.slot 5) (.slot 2)) (r_subF (p_atN (.slot 1)) (.slot 2) (.slot 3)) (r_checks (.slot 5) (.slot 4) (p_allN (.slot 2)) (.slot 0))
    (r_checks (.slot 5) (.slot 4) (.slot 3) (p_specN (.slot 2) (.slot 1) (.slot 0))) (0:V) g q p t d
    (by simpa [r_isM,Peanis.Self.Atom.key,codeModel,Peanis.push] using (paMode (V:=V)))
    (by simpa [r_isG,Peanis.Self.Atom.key,codeModel,Peanis.push] using hg)
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using hs.2.1)
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using hp.1)
    (by simpa [r_isT,Peanis.Self.Atom.key,codeModel,Peanis.push] using ht)
    (by simpa [r_isD,Peanis.Self.Atom.key,codeModel,Peanis.push] using hd)
    (by simpa [r_perm,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hp.2.2)
    (by simpa [SubF,r_subF,p_atN,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hs.2.2)
    (by simpa [PAContextChecks,p_allN,r_checks,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hc) (by rfl)
  simpa [PAContextChecks,proofSpec,r_checks,p_specN,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem actualFiveFive (idx : Nat) (p0 p1 p2 p3 p4 output : Atom) (x0 x1 x2 x3 x4 : V)
    (h0 : HasAtom (p0.symbol:V) (codeModel (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))) p0.key))
    (h1 : HasAtom (p1.symbol:V) (codeModel (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))) p1.key))
    (h2 : HasAtom (p2.symbol:V) (codeModel (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))) p2.key))
    (h3 : HasAtom (p3.symbol:V) (codeModel (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))) p3.key))
    (h4 : HasAtom (p4.symbol:V) (codeModel (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))) p4.key))
    (hidx : ruleAt ruleList idx = some (rule 5 [p0, p1, p2, p3, p4] output)) :
    HasAtom (output.symbol:V) (codeModel (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0)))))) output.key) := by
  let σ : Nat→V := (Peanis.push x4 (Peanis.push x3 (Peanis.push x2 (Peanis.push x1 (Peanis.push x0 (fun _=>0))))))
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
  let cells : List (Nat×V) := [(0,(idx:V)), (1,(output.symbol:V)), (2,codeModel σ output.key), (bindColumn 0,x0), (bindColumn 1,x1), (bindColumn 2,x2), (bindColumn 3,x3), (bindColumn 4,x4), (premColumn 0,j0), (premColumn 1,j1), (premColumn 2,j2), (premColumn 3,j3), (premColumn 4,j4)]
  let g := overlayMany cells
  refine finishRow a b K hp g (overlayManyDefinable cells) idx output.symbol _ _ hidx ?_ ?_ ?_ ?_
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ]
  · simp [rule,quantify,localClause,g,cells,overlayMany,overlay,bindColumn,premColumn,programBindWidth,σ,hj0,hs0,hv0,hj1,hs1,hv1,hj2,hs2,hv2,hj3,hs3,hv3,hj4,hs4,hv4]


def proofSubst (p s t d e : V) : V := forkV 10 (forkV (forkV (forkV p s) t) (forkV d e))

theorem substSort {p s t d e : V} (hp : HasAtom 3 p) (hs : HasAtom 2 s) (ht : HasAtom 2 t) (hd : HasAtom 5 d) (he : HasAtom 5 e) :
    HasAtom 5 (proofSubst p s t d e) := by
  have h := actualFiveFive 32 (r_isF (.slot 4)) (r_isT (.slot 3)) (r_isT (.slot 2)) (r_isD (.slot 1)) (r_isD (.slot 0))
    (r_isD (p_subst (.slot 4) (.slot 3) (.slot 2) (.slot 1) (.slot 0))) p s t d e
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using hp)
    (by simpa [r_isT,Peanis.Self.Atom.key,codeModel,Peanis.push] using hs)
    (by simpa [r_isT,Peanis.Self.Atom.key,codeModel,Peanis.push] using ht)
    (by simpa [r_isD,Peanis.Self.Atom.key,codeModel,Peanis.push] using hd)
    (by simpa [r_isD,Peanis.Self.Atom.key,codeModel,Peanis.push] using he) (by rfl)
  simpa [proofSubst,r_isD,p_subst,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem paSubst {g p q r s t d e : V} (hg : HasAtom 6 g) (hp : PAForm p) (hs : HasAtom 2 s) (ht : HasAtom 2 t)
    (hd : HasAtom 5 d) (he : HasAtom 5 e) (hₛ : FSub (forkV 2 s) p r) (hₜ : FSub (forkV 2 t) p q)
    (hde : PAContextChecks g (eqCode s t) d) (hre : PAContextChecks g r e) : PAContextChecks g q (proofSubst p s t d e) := by
  have h := actualFourteenNine 117 (r_isM (.slot 8)) (r_isG (.slot 7)) (r_isF (.slot 6)) (r_isF (.slot 5))
    (r_isT (.slot 4)) (r_isT (.slot 3)) (r_isD (.slot 2)) (r_isD (.slot 1)) (r_isF (.slot 0)) (r_perm (.slot 8) (.slot 5))
    (r_subF (p_atN (.slot 3)) (.slot 5) (.slot 6)) (r_checks (.slot 8) (.slot 7) (p_eq (.slot 4) (.slot 3)) (.slot 2))
    (r_subF (p_atN (.slot 4)) (.slot 5) (.slot 0)) (r_checks (.slot 8) (.slot 7) (.slot 0) (.slot 1))
    (r_checks (.slot 8) (.slot 7) (.slot 6) (p_subst (.slot 5) (.slot 4) (.slot 3) (.slot 2) (.slot 1))) (0:V) g q p s t d e r
    (by simpa [r_isM,Peanis.Self.Atom.key,codeModel,Peanis.push] using (paMode (V:=V)))
    (by simpa [r_isG,Peanis.Self.Atom.key,codeModel,Peanis.push] using hg)
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using hₜ.2.1)
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using hp.1)
    (by simpa [r_isT,Peanis.Self.Atom.key,codeModel,Peanis.push] using hs)
    (by simpa [r_isT,Peanis.Self.Atom.key,codeModel,Peanis.push] using ht)
    (by simpa [r_isD,Peanis.Self.Atom.key,codeModel,Peanis.push] using hd)
    (by simpa [r_isD,Peanis.Self.Atom.key,codeModel,Peanis.push] using he)
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using hₛ.2.1)
    (by simpa [r_perm,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hp.2.2)
    (by simpa [SubF,r_subF,p_atN,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hₜ.2.2)
    (by simpa [PAContextChecks,eqCode,r_checks,p_eq,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hde)
    (by simpa [SubF,r_subF,p_atN,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hₛ.2.2)
    (by simpa [PAContextChecks,r_checks,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hre) (by rfl)
  simpa [PAContextChecks,proofSubst,r_checks,p_subst,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

end PeanisBridge.TraceSpecProof
