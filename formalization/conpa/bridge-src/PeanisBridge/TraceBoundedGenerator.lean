import PeanisBridge.PAModel
import PeanisBridge.TraceBoundedSyntax
import Peanis.Self.FirstOrderTraceSyntax

namespace PeanisBridge.TraceBoundedGenerator
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge Peanis.Self.FirstOrderTrace
open Peanis.Self.FirstOrderTrace.Formula (T F)
open Peanis.Self.FirstOrderModel
open Peanis.Self (Code Clause Atom)

abbrev BF := (n : Nat) → 𝚺ᴬ₀.Semisentence n

def bTerm (t : T) (n : Nat) : ArithmeticSemiterm Empty n := tauTerm (fun _=>none) n (t n)

def bEq (x y : T) : BF := fun n => .mkSigma (.rel Language.ORing.Rel.eq ![bTerm x n,bTerm y n])
def bLt (x y : T) : BF := fun n => .mkSigma (.rel Language.ORing.Rel.lt ![bTerm x n,bTerm y n])
def bBot : BF := fun _ => ⊥
def bAnd (p q : BF) : BF := fun n => p n ⋏ q n
def bOr (p q : BF) : BF := fun n => p n ⋎ q n

def bSome (bound : T) (p : T→BF) : BF := fun n =>
  FFL.FirstOrder.Bounding.HierarchySymbol.Semiformula.arithmetic_bexs (bTerm bound n) (p (Peanis.Self.FirstOrderTrace.Formula.fresh n) (n+1))
def bEvery (bound : T) (p : T→BF) : BF := fun n =>
  FFL.FirstOrder.Bounding.HierarchySymbol.Semiformula.arithmetic_ball (bTerm bound n) (p (Peanis.Self.FirstOrderTrace.Formula.fresh n) (n+1))

def bBeta (a b i v : T) : BF := fun n =>
  FFL.FirstOrder.Bounding.HierarchySymbol.Semiformula.rew (Rew.subst ![bTerm a n,bTerm b n,bTerm i n,bTerm v n]) PeanisBridge.TraceBoundedSyntax.betaBounded

def bCell (a b row : T) (col : Nat) (k : T→BF) : BF :=
  bSome (Peanis.Self.FirstOrderTrace.Formula.succ a) fun v => bAnd (bBeta a b (Peanis.Self.FirstOrderTrace.Formula.plus (Peanis.Self.FirstOrderTrace.Formula.times row (Peanis.Self.FirstOrderTrace.Formula.lit rowWidth)) (Peanis.Self.FirstOrderTrace.Formula.lit col)) v) (k v)

def bClause (a b i : T) (σ : Nat→T) (bi pi : Nat) : Clause→BF
  | .head h => bCell a b i 1 fun s => bCell a b i 2 fun v =>
    bAnd (bEq s (Peanis.Self.FirstOrderTrace.Formula.lit h.symbol)) (bEq v (Peanis.Self.FirstOrderTrace.Formula.codeTerm σ h.key))
  | .bind c => bCell a b i (bindColumn bi) fun v =>
    bClause a b i (Peanis.push v σ) (bi+1) pi c
  | .need h c => bCell a b i (premColumn pi) fun j => bAnd (bLt j i) (bAnd
    (bCell a b j 1 fun s => bCell a b j 2 fun v =>
      bAnd (bEq s (Peanis.Self.FirstOrderTrace.Formula.lit h.symbol)) (bEq v (Peanis.Self.FirstOrderTrace.Formula.codeTerm σ h.key)))
    (bClause a b i σ bi (pi+1) c))

def bChoices (a b i r : T) (k : Nat) : List Clause→BF
  | [] => bBot
  | c::cs => bOr (bAnd (bEq r (Peanis.Self.FirstOrderTrace.Formula.lit k)) (bClause a b i (fun _=>Peanis.Self.FirstOrderTrace.Formula.zero) 0 0 c))
    (bChoices a b i r (k+1) cs)

def bRow (a b i : T) : BF := bCell a b i 0 fun r => bChoices a b i r 0 ruleList

def bTrace (m p d a b k : T) : BF := bAnd
  (bEvery (Peanis.Self.FirstOrderTrace.Formula.succ k) fun i => bRow a b i)
  (bCell a b k 1 fun s => bCell a b k 2 fun v =>
    bAnd (bEq s (Peanis.Self.FirstOrderTrace.Formula.lit Peanis.Self.question.symbol))
    (bEq v (Peanis.Self.FirstOrderTrace.Formula.codeTerm (Peanis.push d (Peanis.push p (Peanis.push m (fun _=>Peanis.Self.FirstOrderTrace.Formula.zero)))) Peanis.Self.question.key)))

def bTraceOpen : 𝚺ᴬ₀.Semisentence 6 :=
  let slot (i : Nat) : T := fun n => .var (n-6+i)
  bTrace (slot 5) (slot 4) (slot 3) (slot 2) (slot 1) (slot 0) 6

end PeanisBridge.TraceBoundedGenerator
