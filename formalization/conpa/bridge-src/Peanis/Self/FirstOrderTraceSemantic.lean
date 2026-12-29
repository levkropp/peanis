import Peanis.Self.FirstOrderTraceSemanticBase
import Peanis.Self.FirstOrderTraceSound

/- Fixed-witness first-order trace interpretation. Exact M01 Formula and
   already checked M02A APIs, unchanged. Completeness remains separate. -/
namespace Peanis.Self.FirstOrderTrace.Semantic
open Peanis.Self.FirstOrderTrace.Formula
open Peanis.Self.FirstOrderTrace.SemanticBase
set_option genInjectivity false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

private theorem joinTrue {a b : Bool} (ha : a=true) (hb : b=true) : (a && b)=true := by
  rw [ha,hb]
  rfl

private theorem andAssoc (a b c : Bool) : ((a && b) && c) = (a && (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem boolConj {ρ : Env} {p q : Form} {x y : Bool}
    (hp : Holds ρ p ↔ x=true) (hq : Holds ρ q ↔ y=true) :
    Holds ρ (.conj p q) ↔ (x && y)=true := by
  constructor
  · intro h
    have pq := (holds_conj ρ p q).mp h
    exact joinTrue (hp.mp pq.1) (hq.mp pq.2)
  · intro h
    have xy := andTrue h
    exact (holds_conj ρ p q).mpr ⟨hp.mpr xy.1,hq.mpr xy.2⟩

theorem boolEither {ρ : Env} {p q : Form} {x y : Bool}
    (hp : Holds ρ p ↔ x=true) (hq : Holds ρ q ↔ y=true) :
    Holds ρ (.imp p.neg q) ↔ (x || y)=true := by
  cases x with
  | true =>
    constructor
    · intro _; rfl
    · intro _ hn
      exact False.elim (hn (hp.mpr rfl))
  | false =>
    constructor
    · intro h
      exact hq.mp (h (fun ht => Bool.noConfusion (hp.mp ht)))
    · intro h _
      exact hq.mpr h

theorem eqBool {ρ n s t v w} (hs : Good ρ n s v) (ht : Good ρ n t w) :
    Holds ρ (eq s t n) ↔ decide (v=w)=true :=
  (eq_correct hs ht).trans ⟨decide_eq_true,of_decide_eq_true⟩

theorem ltBool {ρ n s t v w} (hs : Good ρ n s v) (ht : Good ρ n t w) :
    Holds ρ (Formula.lt s t n) ↔ decide (v<w)=true :=
  (lt_correct hs ht).trans ⟨decide_eq_true,of_decide_eq_true⟩

theorem withCellBool {ρ n a b row A B R} (col : Nat) (k : T → F) (Q : Nat → Bool)
    (ha : Good ρ n a A) (hb : Good ρ n b B) (hr : Good ρ n row R)
    (h : ∀ v, Holds (ρ.withN v) (k (fresh n) (n+1)) ↔ Q v = true) :
    Holds ρ (withCell a b row col k n) ↔ Q (cell A B R col)=true :=
  withCell_correct col k (fun v => Q v=true) ha hb hr h
    (fun h => Decidable.byContradiction h)

/-- Actual pair of tagged judgment cells, interpreted with a concrete
    valuation of the fixed atom template. -/
theorem atomCells_correct {ρ n a b i A B I σ τ} (h : Atom)
    (ha : Good ρ n a A) (hb : Good ρ n b B) (hi : Good ρ n i I)
    (hσ : ∀ j, Good ρ n (σ j) (τ j)) :
    Holds ρ ((withCell a b i 1 fun s => withCell a b i 2 fun v =>
      both (eq s (lit h.symbol)) (eq v (codeTerm σ h.key))) n) ↔
      (decide (cell A B I 1=h.symbol) && decide (cell A B I 2=h.key.eval τ))=true := by
  apply withCellBool 1 _ (fun s => decide (s=h.symbol) && decide (cell A B I 2=h.key.eval τ)) ha hb hi
  intro s
  apply withCellBool 2 _ (fun v => decide (s=h.symbol) && decide (v=h.key.eval τ)) (ha.under s) (hb.under s) (hi.under s)
  intro v
  exact boolConj
    (eqBool ((fresh_good ρ n s).under v) (goodLit _ _ h.symbol))
    (eqBool (fresh_good (ρ.withN s) (n+1) v)
      (codeTerm_good (fun j => ((hσ j).under s).under v) h.key))

/-- The entire clause compiler has exactly the Boolean local check meaning.
    No arbitrary truth evaluator or hidden premise. -/
theorem clauseFormula_correct {ρ n a b i A B I σ τ} (bi pi : Nat) (c : Clause)
    (ha : Good ρ n a A) (hb : Good ρ n b B) (hi : Good ρ n i I)
    (hσ : ∀ j, Good ρ n (σ j) (τ j)) :
    Holds ρ (clauseFormula a b i σ bi pi c n) ↔ clauseCheck A B I τ bi pi c=true := by
  induction c generalizing ρ n σ τ bi pi with
  | head h =>
    exact atomCells_correct h ha hb hi hσ
  | bind c ih =>
    change Holds ρ ((withCell a b i (bindColumn bi) fun v =>
      clauseFormula a b i (push v σ) (bi+1) pi c) n) ↔
      clauseCheck A B I (push (cell A B I (bindColumn bi)) τ) (bi+1) pi c=true
    apply withCellBool (bindColumn bi) _
      (fun v => clauseCheck A B I (push v τ) (bi+1) pi c) ha hb hi
    intro v
    apply ih (bi+1) pi (ha.under v) (hb.under v) (hi.under v)
    intro j
    cases j with
    | zero => exact fresh_good ρ n v
    | succ j => exact (hσ j).under v
  | need h c ih =>
    change Holds ρ ((withCell a b i (premColumn pi) fun j =>
      both (Formula.lt j i) (both
        (withCell a b j 1 fun s => withCell a b j 2 fun v =>
          both (eq s (lit h.symbol)) (eq v (codeTerm σ h.key)))
        (clauseFormula a b i σ bi (pi+1) c))) n) ↔ _
    apply withCellBool (premColumn pi) _
      (fun j => decide (j<I) && (decide (cell A B j 1=h.symbol) &&
        (decide (cell A B j 2=h.key.eval τ) && clauseCheck A B I τ bi (pi+1) c))) ha hb hi
    intro j
    have gj := fresh_good ρ n j
    have hσ' := fun z => (hσ z).under j
    have tail := ih bi (pi+1) (ha.under j) (hb.under j) (hi.under j) hσ'
    have atom := atomCells_correct h (ha.under j) (hb.under j) gj hσ'
    have bound := ltBool gj (hi.under j)
    have together := boolConj bound (boolConj atom tail)
    rw [andAssoc] at together
    exact together

/-- Auxiliary finite selection checker; actual equality to literal M01
    ruleAt is proved below, not assumed. -/
def choicesCheck (A B I R k : Nat) : List Clause → Bool
  | [] => false
  | c::cs => (decide (R=k) && clauseCheck A B I seedNat 0 0 c) ||
      choicesCheck A B I R (k+1) cs

theorem ruleChoices_correct {ρ n a b i r A B I R} (k : Nat) (cs : List Clause)
    (ha : Good ρ n a A) (hb : Good ρ n b B) (hi : Good ρ n i I) (hr : Good ρ n r R) :
    Holds ρ (ruleChoices a b i r k cs n) ↔ choicesCheck A B I R k cs=true := by
  induction cs generalizing k with
  | nil => exact ⟨False.elim, fun h => Bool.noConfusion h⟩
  | cons c cs ih =>
    exact boolEither
      (boolConj (eqBool hr (goodLit ρ n k))
        (clauseFormula_correct 0 0 c ha hb hi (fun _ => goodZero ρ n)))
      (ih (k+1))

theorem choicesBelow (A B I R k : Nat) (cs : List Clause) (h : R<k) :
    choicesCheck A B I R k cs=false := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih =>
    have neq : R≠k := Nat.ne_of_lt h
    unfold choicesCheck
    rw [decide_eq_false neq]
    exact ih (k+1) (Nat.lt_trans h (Nat.lt_succ_self k))

theorem choicesAtOffset (A B I k j : Nat) (cs : List Clause) :
    choicesCheck A B I (k+j) k cs =
      (match ruleAt cs j with
       | none => false
       | some c => clauseCheck A B I seedNat 0 0 c) := by
  induction cs generalizing k j with
  | nil => cases j <;> rfl
  | cons c cs ih =>
    cases j with
    | zero =>
      change ((decide (k=k) && clauseCheck A B I seedNat 0 0 c) ||
        choicesCheck A B I k (k+1) cs) = clauseCheck A B I seedNat 0 0 c
      rw [decide_eq_true rfl, choicesBelow A B I k (k+1) cs (Nat.lt_succ_self k)]
      cases clauseCheck A B I seedNat 0 0 c <;> rfl
    | succ j =>
      have neq : k+j.succ ≠ k := Nat.ne_of_gt (Nat.lt_of_lt_of_le
        (Nat.lt_succ_self k) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le j)) k))
      change ((decide (k+j.succ=k) && clauseCheck A B I seedNat 0 0 c) ||
        choicesCheck A B I (k+j.succ) (k+1) cs) = _
      rw [decide_eq_false neq]
      change choicesCheck A B I (k+j.succ) (k+1) cs = _
      rw [show k+j.succ = (k+1)+j from (Nat.add_succ k j).trans (Nat.succ_add k j).symm]
      exact ih (k+1) j

theorem rowFormula_correct {ρ n a b i A B I}
    (ha : Good ρ n a A) (hb : Good ρ n b B) (hi : Good ρ n i I) :
    Holds ρ (rowFormula a b i n) ↔ rowCheck A B I=true := by
  have h := withCellBool 0 (fun r => ruleChoices a b i r 0 ruleList)
    (fun R => choicesCheck A B I R 0 ruleList) ha hb hi
    (fun R => ruleChoices_correct 0 ruleList (ha.under R) (hb.under R) (hi.under R) (fresh_good ρ n R))
  have choice := choicesAtOffset A B I 0 (cell A B I 0) ruleList
  rw [Nat.zero_add] at choice
  change _ ↔ (match ruleAt ruleList (cell A B I 0) with
    | none => false
    | some c => clauseCheck A B I seedNat 0 0 c)=true
  exact h.trans ⟨fun e => choice ▸ e, fun e => choice.symm ▸ e⟩

/-- Exact Boolean bounded universal row condition, by ordinary Nat
    recursion. No List.range/decidability library theorem required. -/
theorem rowsCheck_iff (a b k : Nat) :
    rowsCheck a b k=true ↔ ∀ i, i<k+1 → rowCheck a b i=true := by
  induction k with
  | zero =>
    constructor
    · intro h i hi
      have e := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
      subst i
      exact h
    · intro h
      exact h 0 (Nat.lt_succ_self 0)
  | succ k ih =>
    constructor
    · intro h i hi
      have pair := andTrue h
      cases Nat.lt_succ_iff_lt_or_eq.mp hi with
      | inl lt => exact (ih.mp pair.1) i lt
      | inr eq => exact eq.symm ▸ pair.2
    · intro h
      exact joinTrue (ih.mpr (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self (k+1)))))
        (h (k+1) (Nat.lt_succ_self (k+1)))

theorem rowsFormula_correct {ρ n a b k A B K}
    (ha : Good ρ n a A) (hb : Good ρ n b B) (hk : Good ρ n k K) :
    Holds ρ ((every fun i => imp (Formula.lt i (Formula.succ k)) (rowFormula a b i)) n) ↔
      rowsCheck A B K=true := by
  constructor
  · intro h
    apply (rowsCheck_iff A B K).mpr
    intro i hi
    have g := fresh_good ρ n i
    exact (rowFormula_correct (ha.under i) (hb.under i) g).mp
      (h i ((lt_correct g (goodSucc (hk.under i))).mpr hi))
  · intro h i hi
    have g := fresh_good ρ n i
    exact (rowFormula_correct (ha.under i) (hb.under i) g).mpr
      ((rowsCheck_iff A B K).mp h i ((lt_correct g (goodSucc (hk.under i))).mp hi))

theorem inputGood {ρ n m p d M P D} (hm : Good ρ n m M) (hp : Good ρ n p P) (hd : Good ρ n d D) :
    ∀ j, Good ρ n ((push d (push p (push m (fun _ => Formula.zero)))) j) (inputNat M P D j) := by
  intro j
  cases j with
  | zero => exact hd
  | succ j =>
    cases j with
    | zero => exact hp
    | succ j =>
      cases j with
      | zero => exact hm
      | succ j => exact goodZero ρ n

/-- Exact fixed-witness interpretation of the complete generated trace
    formula, for every fixed natural witness and good term valuation. -/
theorem traceFormula_correct {ρ n m p d a b k M P D A B K}
    (hm : Good ρ n m M) (hp : Good ρ n p P) (hd : Good ρ n d D)
    (ha : Good ρ n a A) (hb : Good ρ n b B) (hk : Good ρ n k K) :
    Holds ρ (traceFormula m p d a b k n) ↔ traceCheck M P D A B K=true :=
  boolConj (rowsFormula_correct ha hb hk)
    (atomCells_correct question ha hb hk (inputGood hm hp hd))

/-- EXTERNAL Lean model theorem, not a PA
    derivation. It needs fixed-witness soundness, not completeness. -/
theorem externalConPA : Holds emptyEnv Formula.conPA := by
  intro d a b k h
  let ρ1 := emptyEnv.withN d
  let ρ2 := ρ1.withN a
  let ρ3 := ρ2.withN b
  let ρ4 := ρ3.withN k
  have hd : Good ρ4 4 (fresh 0) d := (((fresh_good emptyEnv 0 d).under a).under b).under k
  have ha : Good ρ4 4 (fresh 1) a := ((fresh_good ρ1 1 a).under b).under k
  have hb : Good ρ4 4 (fresh 2) b := (fresh_good ρ2 2 b).under k
  have hk : Good ρ4 4 (fresh 3) k := fresh_good ρ3 3 k
  have mt := goodLit ρ4 4 (codeM (A:=Nat) .pa)
  have pt := goodLit ρ4 4 (codeF (A:=Nat) .bot)
  exact noFalseTrace d a b k ((traceFormula_correct mt pt hd ha hb hk).mp h)

end Peanis.Self.FirstOrderTrace.Semantic
