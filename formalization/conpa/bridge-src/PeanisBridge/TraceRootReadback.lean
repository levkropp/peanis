import PeanisBridge.TraceClosedInduction
namespace PeanisBridge.TraceRootReadback
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceClosedInduction PeanisBridge.TracePropEntailment PeanisBridge.InverseFormulaCode
open PeanisBridge.TraceHasAtom PeanisBridge.TraceModelRelation PeanisBridge.TraceModelRepack PeanisBridge.TraceGenEmpty PeanisBridge.TracePAFormula PeanisBridge.InverseTermCode
open Peanis.Self.FirstOrderTrace Peanis.Self.Symbolic
open Peanis.Self (Clause Atom Code)
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem forkSquareGap (s : V) : s*s+s < (s+1)*(s+1) := by
  have h : (1:V) ≤ s+1 := le_add_self
  calc
    s*s+s < s*s+s+1 := lt_add_one _
    _ ≤ s*s+s+(s+1) := add_le_add_right h _
    _ = (s+1)*(s+1) := by simp [add_mul,mul_add]

theorem forkLtSum {a b c d : V} (h : a+b<c+d) : forkV a b < forkV c d := by
  have h' := lt_iff_succ_le.mp h
  have hm : (a+b+1)*(a+b+1) ≤ (c+d)*(c+d) := le_trans (Arithmetic.mul_le_mul_left h') (Arithmetic.mul_le_mul_right h')
  unfold forkV
  calc
    (a+b)*(a+b)+a ≤ (a+b)*(a+b)+(a+b) := add_le_add_right le_self_add _
    _ < (a+b+1)*(a+b+1) := forkSquareGap (a+b)
    _ ≤ (c+d)*(c+d) := hm
    _ ≤ (c+d)*(c+d)+c := le_self_add

theorem forkInjective {a b c d : V} (h : forkV a b = forkV c d) : a=c ∧ b=d := by
  have hs : a+b=c+d := by
    rcases lt_trichotomy (a+b) (c+d) with h₁ | he | h₂
    · exact False.elim (_root_.lt_irrefl _ (h ▸ forkLtSum h₁))
    · exact he
    · exact False.elim (_root_.lt_irrefl _ (h.symm ▸ forkLtSum h₂))
  unfold forkV at h
  rw [hs] at h
  have ha := add_left_cancel h
  have hb : c+b=c+d := by simpa only [ha] using hs
  exact ⟨ha,add_left_cancel hb⟩

def outSymbol : Clause→Nat
  | .head h => h.symbol
  | .bind c => outSymbol c
  | .need _ c => outSymbol c

theorem clauseSymbol {a b row : V} {σ : Nat→V} {bi pi : Nat} {c : Clause} (h : clauseRel a b row σ bi pi c) :
    cellRel a b row 1 (outSymbol c : V) := by
  induction c generalizing σ bi pi with
  | head h' =>
    rw [clauseRel.eq_1] at h
    obtain ⟨s,hs,v,hv,hEq,_⟩ := h
    exact hEq ▸ hs
  | bind c ih =>
    rw [clauseRel.eq_2] at h
    obtain ⟨v,hv,hc⟩ := h
    exact ih hc
  | need h' c ih =>
    rw [clauseRel.eq_3] at h
    obtain ⟨j,hj,hlt,ha,hc⟩ := h
    exact ih hc

theorem chooseClause {a b row r : V} {k : Nat} {cs : List Clause} (h : choicesRel a b row r k cs) :
    ∃ i : Fin cs.length, clauseRel a b row (fun _=>0) 0 0 (cs.get i) := by
  induction cs generalizing k with
  | nil => simpa [choicesRel.eq_1] using h
  | cons c cs ih =>
    rw [choicesRel.eq_2] at h
    rcases h with ⟨hr,hc⟩ | ht
    · exact ⟨⟨0,by simp⟩,hc⟩
    · obtain ⟨i,hi⟩ := ih ht
      exact ⟨⟨i.val+1,by simpa using Nat.succ_lt_succ i.isLt⟩,hi⟩

theorem cellUnique {a b row x y : V} {col : Nat} (h₁ : cellRel a b row col x) (h₂ : cellRel a b row col y) : x=y := by
  unfold cellRel at h₁ h₂
  exact ((betaRead_graph _ _ _ _).mp h₁).symm.trans ((betaRead_graph _ _ _ _).mp h₂)

theorem acceptOutputIndex : ∀ i : Fin ruleList.length, outSymbol (ruleList.get i)=27 → i.val=126 := by decide +kernel

theorem acceptClause {a b row : V} (hr : rowRel a b row) (ho : cellRel a b row 1 (27:V)) :
    clauseRel a b row (fun _=>0) 0 0 acceptClosed := by
  obtain ⟨r,hr,hc⟩ := hr
  obtain ⟨i,hi⟩ := chooseClause hc
  have hsym := cellUnique (clauseSymbol hi) ho
  have hn : outSymbol (ruleList.get i)=27 := Nat.cast_inj.mp (by simpa using hsym)
  have hiN := acceptOutputIndex i hn
  have he : i=⟨126,by decide +kernel⟩ := Fin.ext hiN
  rw [he] at hi
  exact hi

theorem atomHas {a b row K : V} {σ : Nat→V} {h : Atom} (hr : row<K) (hp : ∀ i<K, rowRel a b i) (ha : atomRel a b row σ h) :
    HasAtom (h.symbol:V) (codeModel σ h.key) := by
  obtain ⟨s,hs,v,hv,e₁,e₂⟩ := ha
  refine ⟨a,b,K,row,hr,hp,?_,?_⟩
  · unfold cellRel at hs
    simpa [e₁] using (betaRead_graph _ _ _ _).mp hs
  · unfold cellRel at hv
    simpa [e₂] using (betaRead_graph _ _ _ _).mp hv

theorem acceptReadback {p d a b k : V} (h : traceRel 0 p d a b k) : HasAtom 5 d ∧ PAEmptyChecks p d := by
  obtain ⟨hr,hout⟩ := h
  have hk := lt_add_one k
  obtain ⟨s,hs,v,hv,e₁,e₂⟩ := hout
  have ho : cellRel a b k 1 (27:V) := by
    rw [e₁] at hs
    simpa [Peanis.Self.question,r_accepts] using hs
  have hc := acceptClause (hr k hk) ho
  simp only [acceptClosed,rule,quantify,List.foldr_cons,List.foldr_nil,clauseRel.eq_1,clauseRel.eq_2,clauseRel.eq_3] at hc
  obtain ⟨m',hm,p',hp,d',hd,jM,hjM,hlM,hM,jF,hjF,hlF,hF,jD,hjD,hlD,hD,jS,hjS,hlS,hS,jP,hjP,hlP,hP,jC,hjC,hlC,hC,hEnd⟩ := hc
  obtain ⟨s',hs',v',hv',es',ev'⟩ := hEnd
  have e : forkV (forkV m' p') d' = forkV (forkV (0:V) p) d := by
    have he := cellUnique hv' hv
    rw [ev',e₂] at he
    simpa [Peanis.Self.question,r_accepts,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using he
  obtain ⟨eMP,eD⟩ := forkInjective e
  obtain ⟨eM,eP⟩ := forkInjective eMP
  subst m'; subst p'; subst d'
  have hD' := atomHas (lt_trans hlD hk) hr hD
  have hC' := atomHas (lt_trans hlC hk) hr hC
  exact ⟨by simpa [r_isD,Peanis.Self.Atom.key,codeModel,Peanis.push] using hD',
    by simpa [PAEmptyChecks,r_checks,p_nil,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hC'⟩

/-- Every sentence-valued canonical PA axiom witness supplies usable
object proof-code validity, including the previously trace-only finite roots. -/
theorem canonicalRootProvable {w p : V} (hw : 𝗣𝗔.IsAxiomWitness w p) (hc : (ℒₒᵣ).IsSentence p) : ProvableCode (sigmaFormulaCode 0 p) := by
  obtain ⟨d,a,b,k,h⟩ := canonicalRootTrace hw hc
  have ha := acceptReadback h
  exact ⟨d,paFormulaTrace 0 _ hc.1.isUFormula,ha.1,ha.2⟩
end PeanisBridge.TraceRootReadback
