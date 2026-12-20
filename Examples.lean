import Peanis

open Peanis

namespace Examples

def n : Term := .var 0

/-- 0 + n = n needs induction since recursion is on the right. -/
def leftZero : Form := .eq (.add .zero n) n

def proofLeftZero : Proof :=
  .app (.allN (.imp leftZero leftZero.step))
    (.app (leftZero.atN .zero) (.ind leftZero) (.law (.addZero .zero)))
    (.genN (.intro (
      .subst (.eq (.add .zero (.succ (.var 1))) (.succ n))
        (.add .zero n) n .hyp (.law (.addSucc .zero n)))))

theorem zero_add : accept .pa (.allN leftZero) proofLeftZero := by decide +kernel

/-- Recover the ordinary number-theoretic assertion from the interpretation. -/
theorem zero_add_nat (k : Nat) : 0 + k = k :=
  accept_sound zero_add emptyEnv k

/-- The set of multiples of an arbitrary parameter exists. -/
def divides : Form := .exN (.eq (.mul (.var 2) (.var 0)) (.var 1))
theorem multiples : accept .aca0 (.allN divides.comprehension)
    (.genN (.comp divides)) := by decide +kernel

def member : Form := .mem n 0
theorem copySet : accept .aca0 (.allS member.comprehension)
    (.genS (.comp member)) := by decide +kernel

-- Quantifying over sets in a schema body would strengthen the theory.
def forbidden : Form := .allN (.allS (.mem n 0))
example : check .aca0 [] forbidden.comprehension (.comp forbidden) = false := by decide +kernel
example : check .aca0 [] forbidden.inductionAx (.ind forbidden) = false := by decide +kernel
example : accept .pa (.allS member.comprehension) (.genS (.comp member)) = false := by decide +kernel
example : accept .pa (.eq n n) (.law (.refl n)) = false := by decide +kernel
example : accept .pa (.eq .zero .zero) .hole = false := by decide +kernel

-- A fresh binder must shift older hypotheses of the same sort.
example : accept .pa (.allN (.imp (.eq n .zero) (.allN (.eq n .zero))))
    (.genN (.intro (.genN .hyp))) = false := by decide +kernel
example : accept .aca0 (.allS (.imp (.mem .zero 0) (.allS (.mem .zero 0))))
    (.genS (.intro (.genS .hyp))) = false := by decide +kernel

-- A PA conclusion cannot launder a second-order intermediate.
def viaSets : Proof :=
  .app (.allS (.eq .zero .zero)) (.intro (.law (.refl .zero))) (.genS (.law (.refl .zero)))
example : accept .aca0 (.eq .zero .zero) viaSets := by decide +kernel
example : accept .pa (.eq .zero .zero) viaSets = false := by decide +kernel

end Examples
