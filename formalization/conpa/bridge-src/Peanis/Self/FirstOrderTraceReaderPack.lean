import Peanis.Self.FirstOrderTraceReader
import Peanis.Self.FirstOrderTraceBetaPack
import Peanis.Self.FirstOrderTraceSemantic

namespace Peanis.Self.FirstOrderTrace.Flatten

open SemanticBase CRT

theorem cellIndexBound {i col k : Nat} (hi : i<k) (hc : col<rowWidth) :
    i*rowWidth+col < k*rowWidth := by
  rw [Nat.mul_comm i rowWidth,Nat.mul_comm k rowWidth]
  exact (Nat.add_zero (rowWidth*k)) ▸ smaller (s:=0) hi hc

theorem cellCoordinates {i col : Nat} (hc : col<rowWidth) :
    (i*rowWidth+col)/rowWidth=i ∧ (i*rowWidth+col)%rowWidth=col := by
  let n := i*rowWidth+col
  have hm : 0<rowWidth := Nat.lt_of_le_of_lt (Nat.zero_le _) hc
  have e : rowWidth*(n/rowWidth)+n%rowWidth = rowWidth*i+col :=
    (splitNat hm n).trans (congrArg (·+col) (Nat.mul_comm i rowWidth))
  exact splitUnique (Nat.mod_lt n hm) hc e

theorem readerPack (r : Reader) (k : Nat) :
    ∃a b, ∀ i col, i<k → col<rowWidth → r i col=cell a b i col := by
  let seq := fun n => r (n/rowWidth) (n%rowWidth)
  obtain ⟨a,b,h⟩ := betaPack seq (k*rowWidth)
  refine ⟨a,b,?_⟩
  intro i col hi hc
  have e := cellCoordinates (i:=i) hc
  have hp := h (i*rowWidth+col) (cellIndexBound hi hc)
  change cell a b i col= r ((i*rowWidth+col)/rowWidth) ((i*rowWidth+col)%rowWidth) at hp
  rw [e.1,e.2] at hp
  exact hp.symm

theorem numericRows {r : Reader} {k : Nat} (valid : ValidPrefix r (k+1))
    {a b : Nat} (pack : ∀i col, i<k+1 → col<rowWidth → r i col=cell a b i col) :
    rowsCheck a b k=true := by
  apply (Semantic.rowsCheck_iff a b k).mpr
  intro i hi
  have hil : i<k+1 := hi
  have ag : AgreeWidth r (cell a b) i := fun j col hj hc=>pack j col (Nat.lt_of_le_of_lt hj hil) hc
  exact (rowBy_beta a b i) ▸ ((rowBy_agreeWidth ag).symm.trans (valid i hil))

theorem witnessFromReader {r : Reader} {k m p d : Nat}
    (valid : ValidPrefix r (k+1))
    (tag : r k 1=question.symbol)
    (key : r k 2=question.key.eval (inputNat m p d)) :
    HasTrace m p d := by
  obtain ⟨a,b,pack⟩ := readerPack r (k+1)
  refine ⟨a,b,k,?_⟩
  have hs := pack k 1 (Nat.lt_succ_self k) (headerBound 1 (by decide))
  have hk := pack k 2 (Nat.lt_succ_self k) (headerBound 2 (by decide))
  change (rowsCheck a b k && (decide (cell a b k 1=question.symbol) &&
    decide (cell a b k 2=question.key.eval (inputNat m p d)))) = true
  rw [numericRows valid pack,decide_eq_true (hs.symm.trans tag),decide_eq_true (hk.symm.trans key)]
  rfl

end Peanis.Self.FirstOrderTrace.Flatten
