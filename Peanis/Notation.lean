import Peanis.Kernel
import Peanis.Analysis
import Peanis.Self
import Peanis.Mertens
import Lean.Data.Json

/- The agent interface is untrusted. Only 'accept' decides success. -/
namespace Peanis.Protocol
open Lean

def arr (xs : List Json) : Json := .arr xs.toArray

def termJson : Term → Json
  | .var i => arr ["v", i]
  | .zero => 0
  | .succ t => arr ["s", termJson t]
  | .add a b => arr ["+", termJson a, termJson b]
  | .mul a b => arr ["*", termJson a, termJson b]

def formJson : Form → Json
  | .bot => "bot"
  | .eq a b => arr ["=", termJson a, termJson b]
  | .mem t i => arr ["in", termJson t, i]
  | .imp a b => arr ["imp", formJson a, formJson b]
  | .allN p => arr ["all", formJson p]
  | .allS p => arr ["allS", formJson p]

def args (j : Json) : List Json := j.getArr?.toOption.getD #[] |>.toList

partial def readTerm (j : Json) : Except String Term := do
  if let .ok n := j.getNat? then
    if n > 255 then throw "unary literal exceeds 255"
    return Nat.repeat Term.succ n .zero
  match args j with
  | [.str "v", i] => return .var (← i.getNat?)
  | [.str "pair", a, b] => return Analysis.pair (← readTerm a) (← readTerm b)
  | [.str "s", t] => return .succ (← readTerm t)
  | [.str "+", a, b] => return .add (← readTerm a) (← readTerm b)
  | [.str "*", a, b] => return .mul (← readTerm a) (← readTerm b)
  | _ => throw s!"invalid term {j.compress}"

partial def readRat (j : Json) : Except String Analysis.RatExpr := do
  match args j with
  | [.str "qscale", x, n, d] => return (← readRat x).scale (← readTerm n) (← readTerm d)
  | [.str "q+", a, b] => return (← readRat a).add (← readRat b)
  | [.str "q*", a, b] => return (← readRat a).mul (← readRat b)
  | [.str "qneg", a] => return (← readRat a).flip
  | [p,n,d] => return .mkInput (← readTerm p) (← readTerm n) (← readTerm d)
  | _ => throw "expected [positive,negative,denominatorOffset] or a rational expression"

partial def readComplex (j : Json) : Except String Analysis.ComplexExpr := do
  match args j with
  | [.str "cscale", x, n, d] => return (← readComplex x).scale (← readTerm n) (← readTerm d)
  | [.str "c+", a, b] => return (← readComplex a).add (← readComplex b)
  | [.str "c*", a, b] => return (← readComplex a).mul (← readComplex b)
  | [p,n,q,m,d] => return .mkInput (← readTerm p) (← readTerm n) (← readTerm q) (← readTerm m) (← readTerm d)
  | _ => throw "expected [real+,real-,imag+,imag-,denominatorOffset] or a complex expression"

def readEstimate (j : Json) : Except String (Option Analysis.Estimate) := do
  match args j with
  | [.str "qnear", a, b, r, k] =>
    return some (.rat (← readRat a) (← readRat b) (← readTerm r) (← readTerm k))
  | [.str "cnear", a, b, r, k] =>
    return some (.complex (← readComplex a) (← readComplex b) (← readTerm r) (← readTerm k))
  | _ => return none

partial def readForm (j : Json) : Except String Form := do
  if j == .str "bot" then return .bot
  if j == .str "mertens" then return Mertens.target
  if let some est ← readEstimate j then return est.form
  match args j with
  | [.str "peanispeanis", m, p, d] =>
    return Self.atTerms (← readTerm m) (← readTerm p) (← readTerm d)
  | [.str "le", a, b] => return Analysis.le (← readTerm a) (← readTerm b)
  | [.str "lt", a, b] => return Analysis.lt (← readTerm a) (← readTerm b)
  | [.str "within", a, b, r] =>
    return Analysis.Signed.within ⟨← readTerm a, ← readTerm b⟩ (← readTerm r)
  | [.str "qeq", a, b] => return (← readRat a).eq (← readRat b)
  | [.str "qle", a, b] => return (← readRat a).ordered (← readRat b)
  | [.str "ceq", a, b] => return (← readComplex a).eq (← readComplex b)
  | [.str "=", a, b] => return .eq (← readTerm a) (← readTerm b)
  | [.str "in", a, i] => return .mem (← readTerm a) (← i.getNat?)
  | [.str "imp", a, b] => return .imp (← readForm a) (← readForm b)
  | [.str "all", a] => return .allN (← readForm a)
  | [.str "allS", a] => return .allS (← readForm a)
  | [.str "not", a] => return .neg (← readForm a)
  | [.str "and", a, b] => return .conj (← readForm a) (← readForm b)
  | [.str "iff", a, b] => return .iff (← readForm a) (← readForm b)
  | [.str "ex", a] => return .exN (← readForm a)
  | [.str "exS", a] => return .exS (← readForm a)
  | [.str "comp", a] => return .comprehension (← readForm a)
  | [.str "ind", a] => return .inductionAx (← readForm a)
  | _ => throw s!"invalid formula {j.compress}"

end Peanis.Protocol
