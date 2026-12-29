import PeanisBridge.TraceProofSigma

namespace PeanisBridge.TraceModelRelation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge PeanisBridge.TraceBoundedAgreement
open Peanis.Self.FirstOrderTrace Peanis.Self.FirstOrderTrace.Formula
open Peanis.Self.FirstOrderModel
open Peanis.Self (Code Atom Clause)
set_option linter.unusedSectionVars false
set_option maxRecDepth 16384

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

/-- Host interpretation of fixed polynomial templates in an arbitrary
    weak arithmetic model, not a truth evaluator of arbitrary coded formulas. -/
def codeModel (σ : Nat→V) : Code → V
  | .slot i => σ i
  | .lit i => i
  | .inc c => codeModel σ c + 1
  | .pair x y => (codeModel σ x + codeModel σ y) * (codeModel σ x + codeModel σ y) + codeModel σ x

def betaRel (a b i v : V) : Prop := v<1+(i+1)*b ∧ ∃ q, a=q*(1+(i+1)*b)+v

def cellRel (a b row : V) (col : Nat) (v : V) : Prop := betaRel a b (row*(rowWidth : V)+(col : V)) v

theorem numeralModel (ρ : Nat→V) (k : Nat) : termVal (modelOps V) ρ (Peanis.Self.numeral k) = (k:V) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change termVal (modelOps V) ρ (Peanis.Self.numeral k) + 1 = ((k+1:Nat):V)
    rw [ih,Nat.cast_succ]

theorem tvLit (ρ : Nat→V) (n k : Nat) : tv ρ (Peanis.Self.FirstOrderTrace.Formula.lit k) n = (k:V) := numeralModel ρ k

theorem tvCode (ρ : Nat→V) (n : Nat) (σ : Nat→T) (c : Code) :
    tv ρ (codeTerm σ c) n = codeModel (fun j=>tv ρ (σ j) n) c := by
  induction c with
  | slot i => rfl
  | «lit» i => exact tvLit ρ n i
  | inc c ih => exact congrArg (·+1) ih
  | pair x y ix iy =>
    change (tv ρ (codeTerm σ x) n + tv ρ (codeTerm σ y) n) * (tv ρ (codeTerm σ x) n + tv ρ (codeTerm σ y) n) + tv ρ (codeTerm σ x) n = _
    rw [ix,iy]; rfl

theorem trCell {n a b row} (col : Nat) (k : T→F) (Q : V→Prop)
    (ha : StableAt n a) (hb : StableAt n b) (hr : StableAt n row) (ρ : Nat→V)
    (h : ∀ x, tr (Peanis.push x ρ) (k (fresh n)) (n+1) ↔ Q x) :
    tr ρ (withCell a b row col k) n ↔ ∃ x, cellRel (tv ρ a n) (tv ρ b n) (tv ρ row n) col x ∧ Q x := by
  let index := plus (times row (Peanis.Self.FirstOrderTrace.Formula.lit rowWidth)) (Peanis.Self.FirstOrderTrace.Formula.lit col)
  have hi : StableAt n index := stablePlus (stableTimes hr (stableLit _ _)) (stableLit _ _)
  change tr ρ (someN fun x=>both (betaGraph a b index x) (k x)) n ↔ _
  rw [trSome]
  simp only [trBoth, trBeta ha.next hb.next hi.next (stableFresh n), stableVal ha, stableVal hb, stableVal hi, freshVal,h]
  simp [cellRel,betaRel,index,tvPlus,tvTimes,tvLit]


def atomRel (a b row : V) (σ : Nat→V) (h : Atom) : Prop :=
  ∃ s, cellRel a b row 1 s ∧ ∃ v, cellRel a b row 2 v ∧ s = (h.symbol:V) ∧ v = codeModel σ h.key

theorem trAtom {n a b row σ} (h : Atom) (ha : StableAt n a) (hb : StableAt n b)
    (hr : StableAt n row) (hσ : ∀ j, StableAt n (σ j)) (ρ : Nat→V) :
    tr ρ (withCell a b row 1 fun s => withCell a b row 2 fun v =>
       both (eq s (Peanis.Self.FirstOrderTrace.Formula.lit h.symbol)) (eq v (codeTerm σ h.key))) n ↔
       atomRel (tv ρ a n) (tv ρ b n) (tv ρ row n) (fun j=>tv ρ (σ j) n) h := by
  unfold atomRel
  apply trCell 1 _ _ ha hb hr ρ
  intro s
  have t := trCell 2 (fun v=>both (eq (fresh n) (Peanis.Self.FirstOrderTrace.Formula.lit h.symbol)) (eq v (codeTerm σ h.key)))
    (fun v=>s=(h.symbol:V) ∧ v=codeModel (fun j=>tv ρ (σ j) n) h.key) ha.next hb.next hr.next (Peanis.push s ρ) (by
     intro v; rw [trBoth,trEq,trEq,freshVal,stableVal (stableFresh n),freshVal,tvLit,stableVal (stableCode (fun j=>(hσ j).next) h.key),stableVal (stableCode hσ h.key),tvCode])
  rw [stableVal ha,stableVal hb,stableVal hr] at t
  exact t

/-- Native numeric relation for the actual finite clause templates; its
    recursion is on the pinned standard list of rule templates, not on an
    arbitrary nonstandard proof object. -/
def clauseRel (a b row : V) (σ : Nat→V) (bi pi : Nat) : Clause→Prop
  | .head h => atomRel a b row σ h
  | .bind c => ∃ v, cellRel a b row (bindColumn bi) v ∧ clauseRel a b row (Peanis.push v σ) (bi+1) pi c
  | .need h c => ∃ j, cellRel a b row (premColumn pi) j ∧ j<row ∧ atomRel a b j σ h ∧ clauseRel a b row σ bi (pi+1) c

theorem trClause {n a b row σ} (bi pi : Nat) (c : Clause) (ha : StableAt n a) (hb : StableAt n b)
    (hr : StableAt n row) (hσ : ∀ j, StableAt n (σ j)) (ρ : Nat→V) :
    tr ρ (clauseFormula a b row σ bi pi c) n ↔ clauseRel (tv ρ a n) (tv ρ b n) (tv ρ row n) (fun j=>tv ρ (σ j) n) bi pi c := by
  induction c generalizing n σ ρ row bi pi with
  | head h => exact trAtom h ha hb hr hσ ρ
  | bind c ih =>
    apply trCell (bindColumn bi) _ _ ha hb hr ρ
    intro v
    have h' := ih (bi+1) pi ha.next hb.next hr.next (σ:=Peanis.push (fresh n) σ) (by
      intro j; cases j with
      | zero => exact stableFresh n
      | succ j => exact (hσ j).next) (Peanis.push v ρ)
    have hs : (fun j=>tv (Peanis.push v ρ) (Peanis.push (fresh n) σ j) (n+1)) = Peanis.push v (fun j=>tv ρ (σ j) n) := by
      funext j; cases j with
      | zero => exact freshVal ρ n v
      | succ j => exact stableVal (hσ j) ρ v
    rw [stableVal ha,stableVal hb,stableVal hr,hs] at h'
    exact h'
  | need h c ih =>
    apply trCell (premColumn pi) _ _ ha hb hr ρ
    intro j
    rw [trBoth,trBoth,trLt (stableFresh n) hr.next]
    have h' := ih bi (pi+1) ha.next hb.next hr.next (fun z=>(hσ z).next) (Peanis.push j ρ)
    have he := trAtom h ha.next hb.next (stableFresh n) (fun z=>(hσ z).next) (Peanis.push j ρ)
    rw [stableVal ha,stableVal hb,stableVal hr] at h'
    rw [stableVal ha,stableVal hb,freshVal] at he
    have hs : (fun z=>tv (Peanis.push j ρ) (σ z) (n+1)) = (fun z=>tv ρ (σ z) n) := by
      funext z; exact stableVal (hσ z) ρ j
    rw [hs] at h' he
    rw [h',he,stableVal hr,freshVal]


def choicesRel (a b row r : V) (k : Nat) : List Clause→Prop
  | [] => False
  | c::cs => (r=(k:V) ∧ clauseRel a b row (fun _=>0) 0 0 c) ∨ choicesRel a b row r (k+1) cs

def rowRel (a b row : V) : Prop := ∃ r, cellRel a b row 0 r ∧ choicesRel a b row r 0 ruleList

def traceRel (m p d a b k : V) : Prop :=
  (∀ i < k+1, rowRel a b i) ∧ atomRel a b k (Peanis.push d (Peanis.push p (Peanis.push m (fun _=>0)))) Peanis.Self.question

theorem trChoices {n a b row r} (k : Nat) (cs : List Clause) (ha : StableAt n a) (hb : StableAt n b)
    (hr : StableAt n row) (ρ : Nat→V) :
    tr ρ (ruleChoices a b row r k cs) n ↔ choicesRel (tv ρ a n) (tv ρ b n) (tv ρ row n) (tv ρ r n) k cs := by
  induction cs generalizing k with
  | nil => exact Iff.rfl
  | cons c cs ih =>
    rw [ruleChoices,choicesRel,trEither,trBoth,trEq,tvLit,trClause _ _ _ ha hb hr (fun _=>stableZero n) ρ,ih (k+1)]
    rfl

theorem trRow {n a b row} (ha : StableAt n a) (hb : StableAt n b) (hr : StableAt n row) (ρ : Nat→V) :
    tr ρ (rowFormula a b row) n ↔ rowRel (tv ρ a n) (tv ρ b n) (tv ρ row n) := by
  apply trCell 0 _ _ ha hb hr ρ
  intro r
  have e := trChoices 0 ruleList ha.next hb.next hr.next (r:=fresh n) (Peanis.push r ρ)
  rw [stableVal ha,stableVal hb,stableVal hr,freshVal] at e
  exact e

theorem trTrace {n m p d a b k} (hm : StableAt n m) (hp : StableAt n p) (hd : StableAt n d)
    (ha : StableAt n a) (hb : StableAt n b) (hk : StableAt n k) (ρ : Nat→V) :
    tr ρ (traceFormula m p d a b k) n ↔ traceRel (tv ρ m n) (tv ρ p n) (tv ρ d n) (tv ρ a n) (tv ρ b n) (tv ρ k n) := by
  unfold traceFormula traceRel
  rw [trBoth]
  have e1 : tr ρ (every fun i => imp (Peanis.Self.FirstOrderTrace.Formula.lt i (succ k)) (rowFormula a b i)) n ↔ (∀ i < tv ρ k n+1, rowRel (tv ρ a n) (tv ρ b n) i) := by
    change (∀ x : V, tr (Peanis.push x ρ) (Peanis.Self.FirstOrderTrace.Formula.lt (fresh n) (succ k)) (n+1) → tr (Peanis.push x ρ) (rowFormula a b (fresh n)) (n+1)) ↔ _
    simp only [trLt (stableFresh n) (stableSucc hk.next),freshVal, stableVal (stableSucc hk),tvSucc,trRow ha.next hb.next (stableFresh n),stableVal ha,stableVal hb]
  let σ := Peanis.push d (Peanis.push p (Peanis.push m (fun _=>zero)))
  have hs : ∀ j, StableAt n (σ j) := by
    intro j; cases j with
    | zero => exact hd
    | succ j => cases j with
      | zero => exact hp
      | succ j => cases j with
        | zero => exact hm
        | succ j => exact stableZero n
  have hσ : (fun j=>tv ρ (σ j) n) = Peanis.push (tv ρ d n) (Peanis.push (tv ρ p n) (Peanis.push (tv ρ m n) (fun _=>0))) := by
    funext j; cases j with
    | zero => rfl
    | succ j => cases j with
      | zero => rfl
      | succ j => cases j <;> rfl
  have e2 := trAtom Peanis.Self.question ha hb hk hs ρ
  rw [hσ] at e2
  exact and_congr e1 e2


open PeanisBridge.TraceProofSigma PeanisBridge.TraceConBounded

theorem proofSlotStable (i : Nat) : StableAt 3 (proofSlot i) := by
  intro j hj
  change Peanis.Term.var (j+1-3+i) = Peanis.Term.var ((j-3+i)+1)
  apply congrArg Peanis.Term.var
  omega

theorem proofMatrix_native (m p d a b k : V) :
    proofMatrix.val.Evalb ![k,b,a,d,p,m] ↔ traceRel m p d a b k := by
  rw [proofMatrix_agree]
  have h := trTrace (proofSlotStable 2).next.next.next (proofSlotStable 1).next.next.next (proofSlotStable 0).next.next.next
    (stableFresh 3).next.next (stableFresh 4).next (stableFresh 5) (envOf (![k,b,a,d,p,m] : Fin 6→V))
  change truth (modelOps V) (envOf (![k,b,a,d,p,m] : Fin 6→V)) proofMatrixOpen ↔ traceRel m p d a b k at h
  exact h

theorem conMatrix_native (d a b k : V) :
    conMatrix.val.Evalb ![k,b,a,d] ↔ traceRel (Peanis.Self.codeM (A:=Nat) .pa : V) (Peanis.Self.codeF (A:=Nat) .bot : V) d a b k := by
  rw [conMatrix_agree]
  have h := trTrace (stableLit 4 (Peanis.Self.codeM (A:=Nat) .pa)) (stableLit 4 (Peanis.Self.codeF (A:=Nat) .bot))
    (stableFresh 0).next.next.next (stableFresh 1).next.next (stableFresh 2).next (stableFresh 3) (envOf (![k,b,a,d] : Fin 4→V))
  rw [tvLit,tvLit] at h
  change truth (modelOps V) (envOf (![k,b,a,d] : Fin 4→V)) conOpen ↔ _ at h
  exact h

theorem provableSigma_native (m p : V) : provableSigma.val.Evalb ![p,m] ↔ ∃ d a b k, traceRel m p d a b k := by
  rw [provableSigma_eval]
  simp only [proofMatrix_native]

/-- The exact closed consistency statement is negation of the actual
    generic Sigma-one Peanis provability predicate at the literal PA/bot codes,
    in arbitrary PA-minus models. This binds the endpoint for M03C. -/
theorem boundedCon_not_provableSigma : boundedCon.val.Evalb (![] : Fin 0→V) ↔
    ¬provableSigma.val.Evalb ![(Peanis.Self.codeF (A:=Nat) .bot : V),(Peanis.Self.codeM (A:=Nat) .pa : V)] := by
  rw [boundedCon_eval,provableSigma_native]
  simp only [conMatrix_native,not_exists]

end PeanisBridge.TraceModelRelation
