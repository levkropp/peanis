import Peanis.Self.FirstOrderTrace
import Peanis.Self.FirstOrderTraceSyntax

/- Reader-parametric exact checker transport; independent of witness construction. -/
namespace Peanis.Self.FirstOrderTrace.Flatten
set_option genInjectivity false

abbrev Reader := Nat → Nat → Nat

/-- Same actual clause checker, parameterized solely by a table reader. -/
def clauseBy (read : Reader) (i : Nat) (σ : Nat → Nat) (bi pi : Nat) : Clause → Bool
  | .head h => decide (read i 1 = h.symbol) && decide (read i 2 = h.key.eval σ)
  | .bind c => clauseBy read i (push (read i (bindColumn bi)) σ) (bi+1) pi c
  | .need h c =>
      let j := read i (premColumn pi)
      decide (j<i) && (decide (read j 1 = h.symbol) &&
        (decide (read j 2 = h.key.eval σ) && clauseBy read i σ bi (pi+1) c))

def rowBy (read : Reader) (i : Nat) : Bool :=
  match ruleAt ruleList (read i 0) with
  | none => false
  | some c => clauseBy read i seedNat 0 0 c

def rowsBy (read : Reader) : Nat → Bool
  | 0 => rowBy read 0
  | k+1 => rowsBy read k && rowBy read (k+1)

theorem clauseBy_beta (a b i : Nat) (σ : Nat → Nat) (bi pi : Nat) (c : Clause) :
    clauseBy (cell a b) i σ bi pi c = clauseCheck a b i σ bi pi c := by
  induction c generalizing σ bi pi with
  | head h => rfl
  | bind c ih => exact ih _ _ _
  | need h c ih =>
    unfold clauseBy clauseCheck
    rw [ih]

theorem rowBy_beta (a b i : Nat) : rowBy (cell a b) i = rowCheck a b i := by
  unfold rowBy rowCheck
  cases h : ruleAt ruleList (cell a b i 0) with
  | none => rfl
  | some c => exact clauseBy_beta a b i seedNat 0 0 c

theorem rowsBy_beta (a b k : Nat) : rowsBy (cell a b) k = rowsCheck a b k := by
  induction k with
  | zero => exact rowBy_beta a b 0
  | succ k ih =>
    change (rowsBy (cell a b) k && rowBy (cell a b) (k+1)) =
      (rowsCheck a b k && rowCheck a b (k+1))
    rw [ih, rowBy_beta]

def AgreeThrough (r s : Reader) (i : Nat) : Prop := ∀ j col, j≤i → r j col=s j col

def AgreeWidth (r s : Reader) (i : Nat) : Prop :=
  ∀ j col, j≤i → col<rowWidth → r j col=s j col

def ValidPrefix (r : Reader) (k : Nat) : Prop :=
  ∀ i, i<k → rowBy r i=true

theorem clauseBy_agree {r s : Reader} {i : Nat} (ag : AgreeThrough r s i)
    (c : Clause) (σ : Nat→Nat) (bi pi : Nat) :
    clauseBy r i σ bi pi c=clauseBy s i σ bi pi c := by
  induction c generalizing σ bi pi with
  | head q =>
    change (decide (r i 1=q.symbol) && decide (r i 2=q.key.eval σ)) = _
    rw [ag i 1 (Nat.le_refl _),ag i 2 (Nat.le_refl _)]
    rfl
  | bind c ih =>
    change clauseBy r i (push (r i (bindColumn bi)) σ) (bi+1) pi c = _
    rw [ag i (bindColumn bi) (Nat.le_refl _)]
    exact ih _ _ _
  | need q c ih =>
    unfold clauseBy
    rw [ag i (premColumn pi) (Nat.le_refl _)]
    let j := s i (premColumn pi)
    change (decide (j<i) && (decide (r j 1=q.symbol) &&
      (decide (r j 2=q.key.eval σ) && clauseBy r i σ bi (pi+1) c))) =
      (decide (j<i) && (decide (s j 1=q.symbol) &&
      (decide (s j 2=q.key.eval σ) && clauseBy s i σ bi (pi+1) c)))
    by_cases h : j<i
    · rw [ag j 1 (Nat.le_of_lt h),ag j 2 (Nat.le_of_lt h), ih]
    · have e : decide (j<i)=false := decide_eq_false h
      change (decide (j<i) && _) = (decide (j<i) && _)
      rw [e]
      rfl

theorem rowBy_agree {r s : Reader} {i : Nat} (ag : AgreeThrough r s i) :
    rowBy r i=rowBy s i := by
  unfold rowBy
  rw [ag i 0 (Nat.le_refl _)]
  split
  · rfl
  · exact clauseBy_agree ag _ _ _ _

def writeRow (r : Reader) (k : Nat) (row : Nat→Nat) : Reader :=
  fun i col => if i=k then row col else r i col

theorem writeRow_here (r : Reader) (k : Nat) (row : Nat→Nat) (col : Nat) :
    writeRow r k row k col=row col := if_pos rfl

theorem writeRow_before (r : Reader) (k : Nat) (row : Nat→Nat) {i : Nat} (hi : i<k) :
    AgreeThrough r (writeRow r k row) i := by
  intro j col hj
  exact (if_neg (Nat.ne_of_lt (Nat.lt_of_le_of_lt hj hi))).symm

theorem validPrefix_write {r : Reader} {k : Nat} {row : Nat→Nat}
    (h : ValidPrefix r k) (hnew : rowBy (writeRow r k row) k=true) :
    ValidPrefix (writeRow r k row) (k+1) := by
  intro i hi
  by_cases e : i=k
  · rw [e]
    exact hnew
  · have hlt := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) e
    exact (rowBy_agree (writeRow_before r k row hlt)).symm.trans (h i hlt)

/-- Finite concrete rule list shape certificate, interpreted by exact ruleAt. -/
def shapes : List Clause→Bool
  | [] => true
  | c::cs => decide (bindings c≤bindWidth) && (decide (premises c≤premWidth) && shapes cs)

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

theorem shapes_program : shapes ruleList=true := by decide +kernel

theorem shape_lookup {cs : List Clause} (h : shapes cs=true) {n : Nat} {c : Clause}
    (hn : ruleAt cs n=some c) : bindings c≤bindWidth ∧ premises c≤premWidth := by
  induction cs generalizing n with
  | nil => contradiction
  | cons d ds ih =>
    have h1 := andTrue h
    have h2 := andTrue h1.2
    cases n with
    | zero =>
      have e : d=c := Option.some.inj hn
      rw [←e]
      exact ⟨of_decide_eq_true h1.1,of_decide_eq_true h2.1⟩
    | succ n => exact ih h2.2 hn

theorem rule_shape {n : Nat} {c : Clause} (h : ruleAt ruleList n=some c) :
    bindings c≤bindWidth ∧ premises c≤premWidth := shape_lookup shapes_program h

theorem headerBound (j : Nat) (h : j<3) : j<rowWidth := by
  rw [programRowWidth]
  exact Nat.lt_trans h (by decide)

theorem bindBound {bi : Nat} (h : bi<bindWidth) : bindColumn bi<rowWidth := by
  unfold bindColumn
  rw [programRowWidth]
  rw [programBindWidth] at h
  exact Nat.lt_trans (Nat.add_lt_add_left h 3) (by decide)

theorem premBound {pi : Nat} (h : pi<premWidth) : premColumn pi<rowWidth := by
  unfold premColumn
  rw [programBindWidth,programRowWidth]
  rw [programPremWidth] at h
  exact Nat.add_lt_add_left h 12

theorem clauseBy_agreeWidth {r s : Reader} {i : Nat} (ag : AgreeWidth r s i)
    (c : Clause) (σ : Nat→Nat) (bi pi : Nat)
    (hb : bi+bindings c≤bindWidth) (hp : pi+premises c≤premWidth) :
    clauseBy r i σ bi pi c=clauseBy s i σ bi pi c := by
  induction c generalizing σ bi pi with
  | head q =>
    change (decide (r i 1=q.symbol) && decide (r i 2=q.key.eval σ)) = _
    rw [ag i 1 (Nat.le_refl _) (headerBound 1 (by decide)),ag i 2 (Nat.le_refl _) (headerBound 2 (by decide))]
    rfl
  | bind c ih =>
    change bi+(bindings c).succ≤bindWidth at hb
    have blt : bi<bindWidth :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self bi) (Nat.add_le_add_left (Nat.zero_le (bindings c)) (bi+1))) (by rw [Nat.add_assoc,Nat.add_comm 1]; exact hb)
    have hb' : bi+1+bindings c≤bindWidth := by rw [Nat.add_assoc,Nat.add_comm 1]; exact hb
    change clauseBy r i (push (r i (bindColumn bi)) σ) (bi+1) pi c = _
    rw [ag i (bindColumn bi) (Nat.le_refl _) (bindBound blt)]
    exact ih _ _ _ hb' hp
  | need q c ih =>
    change pi+(premises c).succ≤premWidth at hp
    have plt : pi<premWidth :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self pi) (Nat.add_le_add_left (Nat.zero_le (premises c)) (pi+1))) (by rw [Nat.add_assoc,Nat.add_comm 1]; exact hp)
    have hp' : pi+1+premises c≤premWidth := by rw [Nat.add_assoc,Nat.add_comm 1]; exact hp
    unfold clauseBy
    rw [ag i (premColumn pi) (Nat.le_refl _) (premBound plt)]
    let j := s i (premColumn pi)
    change (decide (j<i) && (decide (r j 1=q.symbol) &&
      (decide (r j 2=q.key.eval σ) && clauseBy r i σ bi (pi+1) c))) =
      (decide (j<i) && (decide (s j 1=q.symbol) &&
      (decide (s j 2=q.key.eval σ) && clauseBy s i σ bi (pi+1) c)))
    by_cases h : j<i
    · rw [ag j 1 (Nat.le_of_lt h) (headerBound 1 (by decide)),ag j 2 (Nat.le_of_lt h) (headerBound 2 (by decide)), ih _ _ _ hb hp']
    · have e : decide (j<i)=false := decide_eq_false h
      change (decide (j<i) && _) = (decide (j<i) && _)
      rw [e]
      rfl

theorem rowBy_agreeWidth {r s : Reader} {i : Nat} (ag : AgreeWidth r s i) :
    rowBy r i=rowBy s i := by
  unfold rowBy
  rw [ag i 0 (Nat.le_refl _) (headerBound 0 (by decide))]
  split
  · rfl
  · rename_i c e
    have h := rule_shape e
    exact clauseBy_agreeWidth ag c seedNat 0 0 ((Nat.zero_add _) ▸ h.1) ((Nat.zero_add _) ▸ h.2)

end Peanis.Self.FirstOrderTrace.Flatten
