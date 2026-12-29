import Peanis.Self
import Peanis.Self.Represent

/- Candidate first-order finite Horn trace. No internal Consistency theorem
   is asserted. The witness is one finite table of Horn applications, not an
   evaluator of arbitrary object formulas or a truth predicate. Soundness
   and syntactic scope are in separate modules; completeness and the exact
   arithmetic interpretation remain distinct future gates. -/
namespace Peanis.Self.FirstOrderTrace
set_option genInjectivity false

/-- The finite rule list retains exactly the leaves of the actual program. -/
def clauses : Program → List Clause
  | .rule c => [c]
  | .join l r => clauses l ++ clauses r

def bindings : Clause → Nat
  | .head _ => 0
  | .need _ c => bindings c
  | .bind c => (bindings c).succ

def premises : Clause → Nat
  | .head _ => 0
  | .need _ c => (premises c).succ
  | .bind c => premises c

def ruleList := clauses program
def bindWidth := ruleList.foldl (fun k c => max k (bindings c)) 0
def premWidth := ruleList.foldl (fun k c => max k (premises c)) 0
/-- row columns: rule, conclusion symbol, conclusion key, bind values, premise row references. -/
def rowWidth := 3 + bindWidth + premWidth
def bindColumn (i : Nat) := 3+i
def premColumn (i : Nat) := 3+bindWidth+i

/-- A table is natural-number coded with Gödel's beta, not a set or list quantifier.
    Last row index is k; there are exactly k+1 checked rows. b=0 is allowed,
    since its modulus is always 1. It cannot make unjustified rows valid. -/
def beta (a b i : Nat) : Nat := a % (1 + (i+1)*b)
def cell (a b row col : Nat) := beta a b (row*rowWidth+col)
def seedNat : Nat → Nat := fun _ => 0

/-- Check a single specialization of a clause. All prem references must be
    strictly earlier rows; bind values are chronological pushes, exactly
    matching Steps.specialize. Code.eval here only evaluates fixed finite
    polynomial syntax templates from the pinned Horn program. -/
def clauseCheck (a b i : Nat) (σ : Nat → Nat) (bi pi : Nat) : Clause → Bool
  | .head h => decide (cell a b i 1 = h.symbol) &&
      decide (cell a b i 2 = h.key.eval σ)
  | .bind c => clauseCheck a b i (push (cell a b i (bindColumn bi)) σ) (bi+1) pi c
  | .need h c =>
      let j := cell a b i (premColumn pi)
      decide (j < i) && (decide (cell a b j 1 = h.symbol) &&
      (decide (cell a b j 2 = h.key.eval σ) && clauseCheck a b i σ bi (pi+1) c))

def ruleAt : List Clause → Nat → Option Clause
  | [], _ => none
  | c::_, 0 => some c
  | _::cs, n+1 => ruleAt cs n

def rowCheck (a b i : Nat) : Bool :=
  match ruleAt ruleList (cell a b i 0) with
  | none => false
  | some c => clauseCheck a b i seedNat 0 0 c

def rowsCheck (a b : Nat) : Nat → Bool
  | 0 => rowCheck a b 0
  | k+1 => rowsCheck a b k && rowCheck a b (k+1)

/-- Literal accepted request from the program's question, specialized to m,p,d.
    Input proof/formula codes can be arbitrary Nat; no typed-code assumption. -/
def inputNat (m p d : Nat) : Nat → Nat := push d (push p (push m seedNat))
def traceCheck (m p d a b k : Nat) : Bool :=
  rowsCheck a b k && (decide (cell a b k 1 = question.symbol) &&
    decide (cell a b k 2 = question.key.eval (inputNat m p d)))

def HasTrace (m p d : Nat) : Prop := ∃ a b k, traceCheck m p d a b k = true

theorem andTrue {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true := by
  cases x <;> cases y <;> first | exact ⟨rfl,rfl⟩ | contradiction

/-- Local checker soundness against an arbitrary relation, assuming only the
    actual clause is satisfied and earlier references belong to the relation.
    The argument is independent of any intended truth interpretation. -/
theorem clauseCheck_sound (R : Rel Nat) (a b i : Nat)
    (prior : ∀ j, j<i → R (cell a b j 1) (cell a b j 2))
    (c : Clause) (σ : Nat → Nat) (bi pi : Nat)
    (hc : c.sat R σ) (h : clauseCheck a b i σ bi pi c = true) :
    R (cell a b i 1) (cell a b i 2) := by
  induction c generalizing σ bi pi with
  | head q =>
    have hs := andTrue h
    rw [of_decide_eq_true hs.1, of_decide_eq_true hs.2]
    exact hc
  | bind c ih =>
    exact ih (push (cell a b i (bindColumn bi)) σ) (bi+1) pi
      (hc (cell a b i (bindColumn bi))) h
  | need q c ih =>
    have h1 := andTrue h
    have h2 := andTrue h1.2
    have h3 := andTrue h2.2
    have hp := prior (cell a b i (premColumn pi)) (of_decide_eq_true h1.1)
    rw [of_decide_eq_true h2.1, of_decide_eq_true h3.1] at hp
    exact ih σ bi (pi+1) (hc hp) h3.2

/- Number-only object formula generator. Same binder convention as the existing
   Mertens module. It expands a fixed finite Horn rule list to disjunctions
   of polynomial term equalities and beta cell checks. No membership/allS,
   arbitrary host formula evaluator, unbounded search or oracle.
   The existential encoding is the usual classical first-order constructor;
   constructive Holds interprets the negative encoding, so its precise
   semantic bridge must address double negation explicitly. -/
namespace Formula
abbrev T := Nat → Term
abbrev F := Nat → Form
def zero : T := fun _ => .zero
def lit (n : Nat) : T := fun _ => numeral n
def succ (x : T) : T := fun n => .succ (x n)
def plus (x y : T) : T := fun n => .add (x n) (y n)
def times (x y : T) : T := fun n => .mul (x n) (y n)
def eq (x y : T) : F := fun n => .eq (x n) (y n)
def bot : F := fun _ => .bot
def both (p q : F) : F := fun n => .conj (p n) (q n)
def imp (p q : F) : F := fun n => .imp (p n) (q n)
def neg (p : F) : F := fun n => .neg (p n)
def either (p q : F) : F := imp (neg p) q
def fresh (depth : Nat) : T := fun n => .var (n-(depth+1))
def someN (p : T → F) : F := fun n => .exN (p (fresh n) (n+1))
def every (p : T → F) : F := fun n => .allN (p (fresh n) (n+1))
def le (x y : T) : F := someN fun d => eq (plus x d) y
def lt (x y : T) : F := le (succ x) y
def pairT (x y : T) : T := plus (times (plus x y) (plus x y)) x

def codeTerm (σ : Nat → T) : Code → T
  | .slot i => σ i
  | .lit n => lit n
  | .inc c => succ (codeTerm σ c)
  | .pair x y => pairT (codeTerm σ x) (codeTerm σ y)

/-- First-order remainder graph: q,m,v only ordinary Nat arithmetic. -/
def betaGraph (a b i v : T) : F :=
  let modulus := succ (times (succ i) b)
  both (lt v modulus) (someN fun q => eq a (plus (times q modulus) v))

def withCell (a b row : T) (col : Nat) (k : T → F) : F :=
  someN fun v => both (betaGraph a b (plus (times row (lit rowWidth)) (lit col)) v) (k v)

def clauseFormula (a b i : T) (σ : Nat → T) (bi pi : Nat) : Clause → F
  | .head h =>
      withCell a b i 1 fun s => withCell a b i 2 fun v =>
        both (eq s (lit h.symbol)) (eq v (codeTerm σ h.key))
  | .bind c =>
      withCell a b i (bindColumn bi) fun v =>
        clauseFormula a b i (push v σ) (bi+1) pi c
  | .need h c =>
      withCell a b i (premColumn pi) fun j =>
        both (lt j i) (both
          (withCell a b j 1 fun s => withCell a b j 2 fun v =>
            both (eq s (lit h.symbol)) (eq v (codeTerm σ h.key)))
          (clauseFormula a b i σ bi (pi+1) c))

def ruleChoices (a b i r : T) (k : Nat) : List Clause → F
  | [] => bot
  | c::cs =>
      either (both (eq r (lit k)) (clauseFormula a b i (fun _ => zero) 0 0 c))
        (ruleChoices a b i r (k+1) cs)

def rowFormula (a b i : T) : F :=
  withCell a b i 0 fun r => ruleChoices a b i r 0 ruleList

def traceFormula (m p d a b k : T) : F :=
  both (every fun i => imp (lt i (succ k)) (rowFormula a b i))
    (withCell a b k 1 fun s => withCell a b k 2 fun v =>
      both (eq s (lit question.symbol))
        (eq v (codeTerm (push d (push p (push m (fun _ => zero)))) question.key)))

/-- Open first-order proof relation with number slots m,p,d,a,b,k.
    Scope and semantics are future verified gates, not assumptions. -/
def traceOpen : Form :=
  let slot (i : Nat) : T := fun n => .var (n-6+i)
  traceFormula (slot 5) (slot 4) (slot 3) (slot 2) (slot 1) (slot 0) 6

def proofPredicate (m p d : T) : F :=
  someN fun a => someN fun b => someN fun k => traceFormula m p d a b k

/-- Candidate consistency sentence: no natural proof code and no finite
    arithmetic trace can accept bottom in the PA mode. It is deliberately
    not claimed derivable in PA. No proof of it is included. -/
def conPA : Form :=
  (every fun d => every fun a => every fun b => every fun k =>
    neg (traceFormula (lit (codeM (A:=Nat) .pa))
      (lit (codeF (A:=Nat) .bot)) d a b k)) 0

end Formula
end Peanis.Self.FirstOrderTrace
