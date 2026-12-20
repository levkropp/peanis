import Peanis.Kernel
import Peanis.Model
import Peanis.Analysis

/- PeanisPeanis uses the same code expressions for symbolic execution and
   for arithmetic inside the object theory. Only injectivity is needed.
   The symbol and field sorts prevent confusing a numeral with a pair. -/
namespace Peanis.Self
set_option genInjectivity false

class Algebra (A : Type) where
  z : A
  next : A → A
  fork : A → A → A
  ne : ∀ x, next x ≠ z
  cancel : ∀ {x y}, next x = next y → x = y
  split : ∀ {a b c d}, fork a b = fork c d → a = c ∧ b = d

open Algebra

variable {A : Type} [Algebra A]
def index : Nat → A
  | 0 => z
  | i+1 => next (index i)

theorem index_inj {i j : Nat} (e : index (A := A) i = index j) : i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ _ => exact False.elim (ne _ e.symm)
  | succ i ih =>
    cases j with
    | zero => exact False.elim (ne _ e)
    | succ _ => exact congrArg Nat.succ (ih (cancel e))

def pairing (a b : Nat) := (a+b)*(a+b)+a

private theorem add_cancel {n m k : Nat} (e : n + m = n + k) : m = k := by
  induction n with
  | zero => rw [Nat.zero_add, Nat.zero_add] at e; exact e
  | succ n ih =>
    rw [Nat.succ_add, Nat.succ_add] at e
    exact ih (Nat.succ.inj e)

private theorem strict {a b c d : Nat} (h : a+b < c+d) : pairing a b < pairing c d := by
  let n := a+b
  have ha : a ≤ n := Nat.le_add_right a b
  have hm := Nat.mul_le_mul h h
  have step : (n*n + a).succ ≤ n.succ*n.succ := by
    rw [Nat.succ_mul, Nat.mul_succ]
    exact Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add (Nat.le_refl _) ha))
      (Nat.succ_le_succ (Nat.le_add_right _ _))
  exact Nat.le_trans step (Nat.le_trans hm (Nat.le_add_right _ _))

theorem pairing_inj {a b c d : Nat} (e : pairing a b = pairing c d) : a = c ∧ b = d := by
  have same : a+b = c+d := Nat.le_antisymm
    (Nat.le_of_not_lt (fun h => Nat.ne_of_lt (strict h) e.symm))
    (Nat.le_of_not_lt (fun h => Nat.ne_of_lt (strict h) e))
  unfold pairing at e
  rw [same] at e
  have first := add_cancel e
  rw [first] at same
  exact ⟨first, add_cancel same⟩

instance arithmetic : Algebra Nat where
  z := 0
  next := Nat.succ
  fork := pairing
  ne := fun _ e => nomatch e
  cancel := Nat.succ.inj
  split := pairing_inj

/-- Symbolic values avoid materializing numbers of super-exponential size. -/
inductive Tree where
  | num (n : Nat)
  | pair (a b : Tree)
  deriving DecidableEq, Repr, Hashable

def Tree.bump : Tree → Tree
  | .num n => .num (n+1)
  | .pair a b => .pair (.num 0) (.pair a b)

private theorem numEq {a b : Nat} (h : Tree.num a = Tree.num b) : a = b := by
  cases h
  rfl

private theorem pairEq {a b c d : Tree} (h : Tree.pair a b = Tree.pair c d) :
    a = c ∧ b = d := by
  cases h
  exact ⟨rfl,rfl⟩

instance symbolic : Algebra Tree where
  z := .num 0
  next := Tree.bump
  fork := Tree.pair
  ne := by
    intro x h
    cases x with
    | num n => exact Nat.noConfusion (numEq h)
    | pair => exact Tree.noConfusion h
  cancel := by
    intro x y h
    cases x with
    | num n =>
      cases y with
      | num => exact congrArg Tree.num (Nat.succ.inj (numEq h))
      | pair => exact Tree.noConfusion h
    | pair =>
      cases y with
      | num => exact Tree.noConfusion h
      | pair => exact (pairEq h).2
  split := pairEq

theorem index_num (i : Nat) : index i = Tree.num i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg Tree.bump ih

/-- The four operations in code patterns expand to ordinary arithmetic. -/
inductive Code where
  | slot (i : Nat)
  | lit (n : Nat)
  | inc (c : Code)
  | pair (a b : Code)
  deriving Repr

def Code.eval (σ : Nat → A) : Code → A
  | .slot i => σ i
  | .lit n => index n
  | .inc a => next (a.eval σ)
  | .pair a b => fork (a.eval σ) (b.eval σ)

def numeral : Nat → Term
  | 0 => .zero
  | n+1 => .succ (numeral n)

def Code.term : Code → Term
  | .slot i => .var i
  | .lit n => numeral n
  | .inc a => .succ a.term
  | .pair a b => Analysis.pair a.term b.term

theorem eval_num (ρ : Env) (i : Nat) : (numeral i).eval ρ = index i := by
  induction i with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

theorem Code.corresponds (ρ : Env) (c : Code) : c.term.eval ρ = c.eval ρ.num := by
  induction c with
  | slot => rfl
  | lit n => exact eval_num ρ n
  | inc _ ih => exact congrArg Nat.succ ih
  | pair a b ih ik =>
    exact congr (congrArg pairing ih) ik

end Peanis.Self
