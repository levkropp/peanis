/- Header comparisons in the standalone binary decoders deliberately use
natural-number equality. Lean 4.37.1's generic UInt8 BEq instance refers
to an order package with additional host axioms. No decoder bounds or
wire bytes change. -/
import Init.Data.ByteArray.Basic

namespace Peanis.Compressed

/-- Match a single literal header byte, rejecting a missing byte. -/
def headerByte (b : ByteArray) (i : Nat) (expected : UInt8) : Bool :=
  match b[i]? with
  | none => false
  | some actual => actual.toNat.beq expected.toNat

private theorem natBeqRefl (n : Nat) : n.beq n = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- The primitive comparison has exactly the intended byte semantics. -/
theorem headerByte_correct {b : ByteArray} {i : Nat} {expected : UInt8} :
    headerByte b i expected = true ↔ b[i]? = some expected := by
  unfold headerByte
  cases h : b[i]? with
  | none =>
    exact ⟨fun h => False.elim (Bool.noConfusion h),
      fun h => by cases h⟩
  | some actual =>
    constructor
    · intro h
      exact congrArg some (UInt8.toNat_inj.mp (Nat.eq_of_beq_eq_true h))
    · intro h
      have e : actual = expected := Option.some.inj h
      subst expected
      exact natBeqRefl _

end Peanis.Compressed
