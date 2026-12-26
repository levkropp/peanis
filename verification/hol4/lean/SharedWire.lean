import WireConstructors
/-! Literal byte/row equations of peanisWire, peanisBytes and peanisGeneric.
No JSON, unicode conversion, native proof objects or resource-limit assumptions. -/
namespace HOLPA.Wire

inductive Node where
  | litN (n : Nat) | constTag (tag : Nat) | applyNode (function argument : Nat)
  deriving DecidableEq, Repr

def mkconst (t : Nat) : Option Value :=
  if t>30 then none else if arity t=0 then construct t [] else some (.pending t [])

def apply (f a : Option Value) : Option Value :=
  match f,a with
  | some (.pending t args),some v =>
    let args' := args ++ [v]
    if args'.length < arity t then some (.pending t args')
    else if args'.length=arity t then construct t args' else none
  | _,_=>none

def fetch (vals : List (Option Value)) (i : Nat) : Option Value :=
  (vals[i]?).getD none

def row (vals : List (Option Value)) : Node→Option Value
  | .litN n=>some (.nat n)
  | .constTag t=>mkconst t
  | .applyNode f a=>apply (fetch vals f) (fetch vals a)

def prior (i : Nat) : Node→Bool
  | .litN _=>true
  | .constTag t=>decide (t≤30)
  | .applyNode f a=>decide (f<i) && decide (a<i)

def decode : List Node → List (Option Value) → Option (List (Option Value))
  | [],vals=>some vals
  | n::ns,vals=>if prior vals.length n then decode ns (vals ++ [row vals n]) else none

def select (nodes : List Node) (ti pi : Nat) : Option (Fm×Cert) := do
  let vals ← decode nodes []
  let .form p ← fetch vals ti | none
  let .proof d ← fetch vals pi | none
  return (p,d)

def verify (nodes : List Node) (ti pi : Nat) : Bool :=
  match select nodes ti pi with
  | none=>false
  | some (p,d)=>HOLPA.accept p d

/-- The same wire interpretation handed to the official Peanis PA checker,
    rather than to the independent HOL-mirror checker. -/
def stockVerify (nodes : List Node) (ti pi : Nat) : Bool :=
  match select nodes ti pi with
  | none=>false
  | some (p,d)=>Peanis.accept .pa p.toLean d.toLean

theorem rows_acceptance_exact (nodes : List Node) (ti pi : Nat) :
    verify nodes ti pi=stockVerify nodes ti pi := by
  unfold verify stockVerify
  cases e:select nodes ti pi with
  | none=>rfl
  | some pd=>cases pd with | mk p d=>exact HOLPA.accept_exact p d

def takeLine : List Nat→Option (List Nat×List Nat)
  | []=>none
  | c::cs=>if c=10 then some ([],cs)
    else match takeLine cs with | none=>none | some (line,rest)=>some (c::line,rest)

def splitSpace : List Nat→List (List Nat)
  | []=>[[]]
  | c::cs=>if c=32 then []::splitSpace cs
    else match splitSpace cs with | []=>[[c]] | t::ts=>(c::t)::ts

def digits : List Nat→Nat→Option Nat
  | [],x=>some x
  | c::cs,x=>if c<48 || 57<c then none else digits cs (10*x+(c-48))

def decimal : List Nat→Option Nat
  | []=>none
  | [48]=>some 0
  | 48::_::_=>none
  | cs=>digits cs 0

def parseRow : List (List Nat)→Option Node
  | [[78],s]=>do return .litN (← decimal s)
  | [[67],s]=>do let t←decimal s; if t≤30 then some (.constTag t) else none
  | [[65],x,y]=>do return .applyNode (← decimal x) (← decimal y)
  | _=>none

def parseRows : Nat→List Nat→Option (List Node×List Nat)
  | 0,inp=>some ([],inp)
  | k+1,inp=>do
    let (line,rest)←takeLine inp
    let node←parseRow (splitSpace line)
    let (nodes,tail)←parseRows k rest
    return (node::nodes,tail)

def parseRoot (ch : Nat) (inp : List Nat) : Option (Nat×List Nat) := do
  let (line,rest)←takeLine inp
  match splitSpace line with
  | [[c],s]=>if c=ch then do return ((←decimal s),rest) else none
  | _=>none

def certificateHeader : List Nat := [77,49,50,45,67,79,78,83,84,82,85,67,84,79,82,45,49]
def authorityHeader : List Nat := [77,49,50,45,84,65,82,71,69,84,45,49]

def parseStream (inp : List Nat) : Option (List Node×Nat×Nat) := do
  let (line,rest)←takeLine inp
  match splitSpace line with
  | [hdr,cnt]=>do
    if hdr≠certificateHeader then none else
      let n←decimal cnt
      if 2000000<n then none else
        let (nodes,tail)←parseRows n rest
        let (ti,tail2)←parseRoot 84 tail
        let (pi,tail3)←parseRoot 80 tail2
        if tail3=[] ∧ ti<n ∧ pi<n then some (nodes,ti,pi) else none
  | _=>none

def verifyBytes (bytes : List Nat) : Bool :=
  match parseStream bytes with
  | none=>false
  | some (ns,ti,pi)=>verify ns ti pi

def stockVerifyBytes (bytes : List Nat) : Bool :=
  match parseStream bytes with
  | none=>false
  | some (ns,ti,pi)=>stockVerify ns ti pi

theorem bytes_acceptance_exact (bytes : List Nat) :
    verifyBytes bytes=stockVerifyBytes bytes := by
  unfold verifyBytes stockVerifyBytes
  cases e:parseStream bytes with
  | none=>rfl
  | some p=>rcases p with ⟨ns,ti,pi⟩; exact rows_acceptance_exact ns ti pi

def verifyAgainst (expected : Fm) (bytes : List Nat) : Bool :=
  match parseStream bytes with
  | none=>false
  | some (ns,ti,pi)=>
    match select ns ti pi with
    | none=>false
    | some (p,d)=>decide (p=expected) && HOLPA.accept p d

def stockVerifyAgainst (expected : Fm) (bytes : List Nat) : Bool :=
  match parseStream bytes with
  | none=>false
  | some (ns,ti,pi)=>
    match select ns ti pi with
    | none=>false
    | some (p,d)=>decide (p.toLean=expected.toLean) && Peanis.accept .pa p.toLean d.toLean

theorem against_acceptance_exact (expected : Fm) (bytes : List Nat) :
    verifyAgainst expected bytes=stockVerifyAgainst expected bytes := by
  unfold verifyAgainst stockVerifyAgainst
  cases e:parseStream bytes with
  | none=>rfl
  | some p=>
    rcases p with ⟨ns,ti,pi⟩
    change (match select ns ti pi with
      | none=>false
      | some (p,d)=>decide (p=expected) && HOLPA.accept p d) =
      (match select ns ti pi with
      | none=>false
      | some (p,d)=>decide (p.toLean=expected.toLean) && Peanis.accept .pa p.toLean d.toLean)
    cases h:select ns ti pi with
    | none=>rfl
    | some q=>cases q with | mk p d=>exact congrTwo Bool.and (eq_exact p expected) (HOLPA.accept_exact p d)

def targetNodeOK : Node→Bool
  | .litN _ | .applyNode ..=>true
  | .constTag t=>decide (t≤10)

def parseTargetPrefix (input : List Nat) : Option (List Node×Nat×List Nat) := do
  let (line,rest)←takeLine input
  match splitSpace line with
  | [hdr,cnt]=>do
    if hdr≠authorityHeader then none else
      let n←decimal cnt
      if 2000000<n then none else
        let (nodes,tail)←parseRows n rest
        if !(nodes.all targetNodeOK) then none else
          let (ti,rem)←parseRoot 84 tail
          if ti<n then some (nodes,ti,rem) else none
  | _=>none

def targetRoot (nodes : List Node) (ti : Nat) : Option Fm := do
  let vals←decode nodes []
  let .form p←fetch vals ti | none
  if fscoped p 0 0 && first p then some p else none

def parseTargetStream (authority : List Nat) : Option Fm := do
  let (nodes,ti,[])←parseTargetPrefix authority | none
  targetRoot nodes ti

def verifyGeneric (bytes : List Nat) : Bool :=
  match parseTargetPrefix bytes with
  | none=>false
  | some (nodes,ti,rest)=>
    match targetRoot nodes ti with
    | none=>false
    | some p=>verifyAgainst p rest

def stockVerifyGeneric (bytes : List Nat) : Bool :=
  match parseTargetPrefix bytes with
  | none=>false
  | some (nodes,ti,rest)=>
    match targetRoot nodes ti with
    | none=>false
    | some p=>stockVerifyAgainst p rest

theorem generic_acceptance_exact (bytes : List Nat) :
    verifyGeneric bytes=stockVerifyGeneric bytes := by
  unfold verifyGeneric stockVerifyGeneric
  cases e:parseTargetPrefix bytes with
  | none=>rfl
  | some p=>
    rcases p with ⟨ns,ti,rest⟩
    change (match targetRoot ns ti with | none=>false | some p=>verifyAgainst p rest) =
      (match targetRoot ns ti with | none=>false | some p=>stockVerifyAgainst p rest)
    cases h:targetRoot ns ti with
    | none=>rfl
    | some p=>exact against_acceptance_exact p rest

def acceptHeader : List Nat := [65,67,67,69,80,84,45,80,65,45,65,85,84,72,45,49,10]
def acceptFooter : List Nat := [69,78,68,45,80,65,45,65,67,67,69,80,84,45,49,10]
def rejectRecord : List Nat := [82,69,74,69,67,84,45,80,65,45,49,10]
def genericRecord (bytes : List Nat) : List Nat :=
  if verifyGeneric bytes then acceptHeader ++ bytes ++ acceptFooter else rejectRecord
def stockGenericRecord (bytes : List Nat) : List Nat :=
  if stockVerifyGeneric bytes then acceptHeader ++ bytes ++ acceptFooter else rejectRecord

theorem record_exact (bytes : List Nat) : genericRecord bytes=stockGenericRecord bytes :=
  congrArg (fun b : Bool=>if b then acceptHeader++bytes++acceptFooter else rejectRecord)
    (generic_acceptance_exact bytes)

#print axioms rows_acceptance_exact
#print axioms bytes_acceptance_exact
#print axioms against_acceptance_exact
#print axioms generic_acceptance_exact
#print axioms record_exact
end HOLPA.Wire
