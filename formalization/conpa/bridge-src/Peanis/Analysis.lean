import Peanis.Model

/- All operators here are abbreviations for first-order arithmetic formulas
   and terms. No field, order or analytic axioms are added to the checker. -/
namespace Peanis.Analysis
set_option genInjectivity false

def le (a b : Term) : Form := .exN (.eq (.add a.up (.var 0)) b.up)
def lt (a b : Term) : Form := le (.succ a) b

/-- Numerator p - n. Keeping both entries avoids truncated subtraction. -/
structure Signed where
  pos : Term
  neg : Term

namespace Signed
def flip (x : Signed) : Signed := ⟨x.neg,x.pos⟩
def add (x y : Signed) : Signed := ⟨.add x.pos y.pos, .add x.neg y.neg⟩
def scale (x : Signed) (t : Term) : Signed := ⟨.mul x.pos t, .mul x.neg t⟩
def mul (x y : Signed) : Signed :=
  ⟨.add (.mul x.pos y.pos) (.mul x.neg y.neg),
   .add (.mul x.neg y.pos) (.mul x.pos y.neg)⟩

def within (x : Signed) (r : Term) : Form :=
  .conj (le x.pos (.add x.neg r)) (le x.neg (.add x.pos r))
end Signed

/-- Positive denominators are constructed using successor or multiplication.
    The denominator offset d in an input tuple denotes d+1. -/
structure RatExpr where
  num : Signed
  den : Term
  positive : ∀ ρ, 0 < den.eval ρ

namespace RatExpr
def mkInput (a b d : Term) : RatExpr := ⟨⟨a,b⟩,.succ d,fun _ => Nat.succ_pos _⟩
def scale (x : RatExpr) (n d : Term) : RatExpr :=
  ⟨x.num.scale n, .mul x.den (.succ d),fun ρ => Nat.mul_pos (x.positive ρ) (Nat.succ_pos _)⟩
def flip (x : RatExpr) : RatExpr := ⟨x.num.flip,x.den,x.positive⟩
def add (x y : RatExpr) : RatExpr :=
  ⟨(x.num.scale y.den).add (y.num.scale x.den), .mul x.den y.den,
    fun ρ => Nat.mul_pos (x.positive ρ) (y.positive ρ)⟩
def mul (x y : RatExpr) : RatExpr :=
  ⟨x.num.mul y.num, .mul x.den y.den,fun ρ => Nat.mul_pos (x.positive ρ) (y.positive ρ)⟩
def eq (x y : RatExpr) : Form :=
  let z := x.add y.flip
  .eq z.num.pos z.num.neg
def ordered (x y : RatExpr) : Form :=
  let z := x.add y.flip
  le z.num.pos z.num.neg
def near (x y : RatExpr) (r k : Term) : Form :=
  let z := x.add y.flip
  (z.num.scale (.succ k)).within (.mul z.den r)
end RatExpr

structure ComplexExpr where
  re : Signed
  im : Signed
  den : Term
  positive : ∀ ρ, 0 < den.eval ρ

namespace ComplexExpr
def mkInput (a b c d h : Term) : ComplexExpr :=
  ⟨⟨a,b⟩,⟨c,d⟩,.succ h,fun _ => Nat.succ_pos _⟩
def scale (x : ComplexExpr) (n d : Term) : ComplexExpr :=
  ⟨x.re.scale n, x.im.scale n, .mul x.den (.succ d),
    fun ρ => Nat.mul_pos (x.positive ρ) (Nat.succ_pos _)⟩
def real (x : ComplexExpr) : RatExpr := ⟨x.re,x.den,x.positive⟩
def imag (x : ComplexExpr) : RatExpr := ⟨x.im,x.den,x.positive⟩
def add (x y : ComplexExpr) : ComplexExpr :=
  ⟨(x.re.scale y.den).add (y.re.scale x.den),
   (x.im.scale y.den).add (y.im.scale x.den), .mul x.den y.den,
    fun ρ => Nat.mul_pos (x.positive ρ) (y.positive ρ)⟩
def mul (x y : ComplexExpr) : ComplexExpr :=
  ⟨(x.re.mul y.re).add (x.im.mul y.im).flip,
   (x.re.mul y.im).add (x.im.mul y.re), .mul x.den y.den,
    fun ρ => Nat.mul_pos (x.positive ρ) (y.positive ρ)⟩
def eq (x y : ComplexExpr) : Form := .conj (x.real.eq y.real) (x.imag.eq y.imag)
def near (x y : ComplexExpr) (r k : Term) : Form :=
  .conj (x.real.near y.real r k) (x.imag.near y.imag r k)
end ComplexExpr

/-- Preserve the top-level notation for the optional integer inequality in
    an export. The checker still sees only the expanded arithmetic formula. -/
inductive Estimate where
  | rat (x y : RatExpr) (r k : Term)
  | complex (x y : ComplexExpr) (r k : Term)

def Estimate.form : Estimate → Form
  | .rat x y r k => x.near y r k
  | .complex x y r k => x.near y r k

/-- Integer pairing for graph-coded sequences. -/
def pair (n p : Term) := Term.add (.mul (.add n p) (.add n p)) n

end Peanis.Analysis
