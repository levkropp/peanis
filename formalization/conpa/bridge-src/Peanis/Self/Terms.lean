import Peanis.Self.Encoding
import Peanis.Conservation.Substitution

namespace Peanis.Self
open Algebra

private theorem addEq {a b c d : Term} (h : Term.add a b = Term.add c d) :
    a = c ∧ b = d := by
  cases h
  exact ⟨rfl,rfl⟩

private theorem mulLeftEq {a b c d : Term} (h : Term.mul a b = Term.mul c d) :
    a = c := by
  cases h
  rfl

/-- A third interpretation: actual Peanis number terms. -/
instance syntaxCodes : Algebra Term where
  z := .zero
  next := .succ
  fork := Analysis.pair
  ne := fun _ e => nomatch e
  cancel := by intro _ _ h; cases h; rfl
  split := by
    intro a b c d h
    obtain ⟨square,ha⟩ := addEq h
    exact ⟨ha,(addEq (mulLeftEq square)).2⟩

theorem numeral_sub (σ : Nat → Term) (n : Nat) :
    (numeral n).sub σ = index n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg Term.succ ih

theorem Code.sub (σ : Nat → Term) (c : Code) :
    c.term.sub σ = c.eval σ := by
  induction c with
  | slot => rfl
  | lit n => exact numeral_sub σ n
  | inc _ ih => exact congrArg Term.succ ih
  | pair _ _ il ir => exact Conservation.binary Analysis.pair il ir

/-- Every code used as a numeral denotes its arithmetic encoding, with no
    free variables. The constructors below preserve both facts together. -/
structure Represents (ρ : Env) (t : Term) (n : Nat) : Prop where
  closed : t.scoped 0
  eval : t.eval ρ = n

theorem repN (ρ : Env) (i : Nat) : Represents ρ (index i) (index i) := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ _ ih => exact ⟨ih.closed,congrArg Nat.succ ih.eval⟩

theorem repPair {ρ : Env} {x y : Term} {a b : Nat}
    (hx : Represents ρ x a) (hy : Represents ρ y b) :
    Represents ρ (fork x y) (fork a b) := by
  have s := Conservation.both hx.closed hy.closed
  exact ⟨Conservation.both (Conservation.both s s) hx.closed,
    Conservation.binary pairing hx.eval hy.eval⟩

end Peanis.Self
