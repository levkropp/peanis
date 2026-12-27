/-
Source-only proposal for Peanis 0.0.4, pinned v3 calculus.
This is not a change to the trusted kernel or a verified performance claim.
The compressed format has separate topological term, formula, context, and
sequent proof pools. It never constructs Peanis.Proof, expands a referenced
proof subtree, or calls the original recursive check on a proof tree.
-/
import Peanis.Kernel
namespace Peanis.Compressed
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

structure Limits where
  maxPacketBytes : Nat := 100000000
  maxVarintBytes : Nat := 10
  maxTermRows : Nat := 1000000
  maxFormRows : Nat := 1000000
  maxContextRows : Nat := 1000000
  maxProofRows : Nat := 1000000
  maxCheckKeys : Nat := 2000000
  maxDepth : Nat := 8192
  maxVariable : Nat := 1000000
  maxSyntax : Nat := 1000000
  maxContextDepth : Nat := 100000
  maxContextSyntax : Nat := 1000000

-- Fixed-arity separate pools: impossible to confuse a formula reference
-- with a proof reference via a raw generic constructor application.
inductive TermRow where
  | var (i : Nat)
  | zero
  | succ (a : Nat)
  | add (a b : Nat)
  | mul (a b : Nat)
  deriving Repr

-- PA only: no set variables or set quantifiers.
inductive FormRow where
  | bot
  | eq (a b : Nat)
  | imp (a b : Nat)
  | allN (a : Nat)
  deriving Repr

inductive ContextRow where
  | nil
  | cons (head tail : Nat) -- head is a form id, tail an earlier context id
  deriving Repr

inductive LawRow where
  | refl (a : Nat)
  | injective (a b : Nat)
  | nonzero (a : Nat)
  | addZero (a : Nat)
  | addSucc (a b : Nat)
  | mulZero (a : Nat)
  | mulSucc (a b : Nat)
  deriving Repr

inductive Rule where
  | hyp
  | law (l : LawRow)
  | intro (body : Nat)
  | app (a f x : Nat)
  | dne (d : Nat)
  | genN (d : Nat)
  | specN (a t d : Nat)
  | subst (a t u e d : Nat)
  | ind (a : Nat)
  deriving Repr

structure ProofRow where
  context : Nat
  goal : Nat
  rule : Rule
  deriving Repr

structure Packet where
  terms : Array TermRow
  forms : Array FormRow
  contexts : Array ContextRow
  proofs : Array ProofRow
  root : Nat
  deriving Repr

-- Source-level expanded syntax counts, computed from child counts rather
-- than by expanding DAGs. Each materialized formula/term is constructed once
-- from immutable previous values; children are retained by reference in the
-- Lean runtime. A conservative cap also bounds potentially expanding
-- substitutions and induction motives. Formal soundness below is independent
-- of caps; a complete tight resource theorem is a separate milestone.
structure SizedTerm where
  val : Term
  cost : Nat
structure SizedForm where
  val : Form
  cost : Nat
structure SizedCtx where
  val : List Form
  depth : Nat
  cost : Nat

def guard (b : Bool) : Option Unit := if b then some () else none

private def termBound (lim : Limits) (t : Term) (cost : Nat) : Option SizedTerm := do
  guard (decide (cost ≤ lim.maxSyntax))
  return ⟨t,cost⟩

def readTerm (lim : Limits) (pool : Array SizedTerm) : TermRow → Option SizedTerm
  | .var i => do
    guard (decide (i ≤ lim.maxVariable))
    termBound lim (.var i) 1
  | .zero => termBound lim .zero 1
  | .succ a => do
    let x ← pool[a]?
    termBound lim (.succ x.val) (x.cost+1)
  | .add a b => do
    let x ← pool[a]?
    let y ← pool[b]?
    termBound lim (.add x.val y.val) (x.cost+y.cost+1)
  | .mul a b => do
    let x ← pool[a]?
    let y ← pool[b]?
    termBound lim (.mul x.val y.val) (x.cost+y.cost+1)

private def formBound (lim : Limits) (f : Form) (cost : Nat) : Option SizedForm := do
  guard (decide (cost ≤ lim.maxSyntax))
  return ⟨f,cost⟩

def readForm (lim : Limits) (terms : Array SizedTerm) (pool : Array SizedForm) :
    FormRow → Option SizedForm
  | .bot => formBound lim .bot 1
  | .eq a b => do
    let x ← terms[a]?
    let y ← terms[b]?
    formBound lim (.eq x.val y.val) (x.cost+y.cost+1)
  | .imp a b => do
    let x ← pool[a]?
    let y ← pool[b]?
    formBound lim (.imp x.val y.val) (x.cost+y.cost+1)
  | .allN a => do
    let x ← pool[a]?
    formBound lim (.allN x.val) (x.cost+1)

private def readCtx (lim : Limits) (forms : Array SizedForm) (pool : Array SizedCtx) :
    ContextRow → Option SizedCtx
  | .nil => some ⟨[],0,0⟩
  | .cons i j => do
    let f ← forms[i]?
    let g ← pool[j]?
    guard (decide (g.depth+1 ≤ lim.maxContextDepth))
    guard (decide (f.cost+g.cost ≤ lim.maxContextSyntax))
    return ⟨f.val::g.val,g.depth+1,f.cost+g.cost⟩

def readLaw (terms : Array SizedTerm) : LawRow → Option (Law × Nat)
  | .refl a => do let x ← terms[a]?; return (.refl x.val, x.cost)
  | .injective a b => do let x ← terms[a]?; let y ← terms[b]?; return (.injective x.val y.val, x.cost+y.cost)
  | .nonzero a => do let x ← terms[a]?; return (.nonzero x.val, x.cost)
  | .addZero a => do let x ← terms[a]?; return (.addZero x.val, x.cost)
  | .addSucc a b => do let x ← terms[a]?; let y ← terms[b]?; return (.addSucc x.val y.val, x.cost+y.cost)
  | .mulZero a => do let x ← terms[a]?; return (.mulZero x.val, x.cost)
  | .mulSucc a b => do let x ← terms[a]?; let y ← terms[b]?; return (.mulSucc x.val y.val, x.cost+y.cost)

-- Use an explicit context equality decision; comparison is ordered and
-- exact (not a multiset, subset, length, or hash comparison).
def decContext : (a b : List Form) → Decidable (a=b)
  | [], [] => isTrue rfl
  | [], _::_ => isFalse (fun h=>nomatch h)
  | _::_, [] => isFalse (fun h=>nomatch h)
  | x::xs, y::ys =>
    if e : x=y then
      match decContext xs ys with
      | isTrue t => isTrue (e ▸ t ▸ rfl)
      | isFalse t => isFalse (fun h=>t (List.cons.inj h).2)
    else isFalse (fun h=>e (List.cons.inj h).1)

-- No Proof tree is stored. Proof fields are erased from executable data.
-- Importantly, every prior row stores the exact admitted sequent, not just
-- a successful Boolean or a proposition without its local context.
structure Checked where
  context : List Form
  goal : Form
  valid : Derives .pa context goal

structure At (g : List Form) (p : Form) : Type where
  valid : Derives .pa g p

private def reference (prior : Array Checked) (i : Nat) (g : List Form) (p : Form) :
    Option (At g p) := do
  let s ← prior[i]?
  letI := decContext s.context g
  if hg : s.context = g then
    if hp : s.goal = p then
      return ⟨hg ▸ hp ▸ s.valid⟩
    else none
  else none

private def requireGoal (p q : Form) (d : Derives .pa [] q) : Option (At [] p) :=
  if h : q=p then some ⟨h ▸ d⟩ else none

-- A node is checked once against already admitted prior rows. The input
-- specifies its exact context and conclusion, and every rule derives the
-- exact sequents demanded by the existing calculus, including de Bruijn
-- shifts for genN and substitution in specN/subst.
private def checkRow (lim : Limits) (terms : Array SizedTerm) (forms : Array SizedForm)
    (contexts : Array SizedCtx) (prior : Array Checked) (row : ProofRow) :
    Option Checked := do
  let g ← contexts[row.context]?
  let p ← forms[row.goal]?
  if Theory.pa.permits p.val then
    match row.rule with
    | .hyp =>
      letI := decHyp p.val g.val
      if h : p.val ∈ g.val then return ⟨g.val,p.val,.hyp h⟩ else none
    | .law raw => do
      let (l,cost) ← readLaw terms raw
      guard (decide (4*cost+8 ≤ lim.maxSyntax))
      if h : l.claim = p.val then
        return ⟨g.val,p.val,h ▸ Derives.law l⟩
      else none
    | .intro body =>
      match p.val with
      | .imp a b => do
        guard (decide (g.depth+1 ≤ lim.maxContextDepth))
        guard (decide (g.cost+p.cost ≤ lim.maxContextSyntax))
        if ha : Theory.pa.permits a = true then
          let d ← reference prior body (a::g.val) b
          return ⟨g.val,.imp a b,.intro ha d.valid⟩
        else none
      | _ => none
    | .app a f x => do
      let q ← forms[a]?
      guard (decide (q.cost+p.cost+1 ≤ lim.maxSyntax))
      if ha : Theory.pa.permits q.val = true then
        let df ← reference prior f g.val (.imp q.val p.val)
        let dx ← reference prior x g.val q.val
        return ⟨g.val,p.val,.app ha df.valid dx.valid⟩
      else none
    | .dne d => do
      guard (decide (p.cost+4 ≤ lim.maxSyntax))
      let dd ← reference prior d g.val p.val.neg.neg
      return ⟨g.val,p.val,.dne dd.valid⟩
    | .genN d =>
      match p.val with
      | .allN a => do
        -- Existing Form.upN preserves node count; full context cost already capped.
        let dd ← reference prior d (g.val.map Form.upN) a
        return ⟨g.val,.allN a,.genN dd.valid⟩
      | _ => none
    | .specN a t d => do
      let q ← forms[a]?
      let v ← terms[t]?
      guard (decide (q.cost*(v.cost+1)+1 ≤ lim.maxSyntax))
      if hq : Theory.pa.permits q.val = true then
        if e : q.val.atN v.val = p.val then
          let dd ← reference prior d g.val (.allN q.val)
          return ⟨g.val,p.val,e ▸ Derives.specN v.val hq dd.valid⟩
        else none
      else none
    | .subst a t u e d => do
      let q ← forms[a]?
      let x ← terms[t]?
      let y ← terms[u]?
      guard (decide (q.cost*(x.cost+y.cost+1)+x.cost+y.cost+1 ≤ lim.maxSyntax))
      if hq : Theory.pa.permits q.val = true then
        if eq : q.val.atN y.val = p.val then
          let de ← reference prior e g.val (.eq x.val y.val)
          let dd ← reference prior d g.val (q.val.atN x.val)
          return ⟨g.val,p.val,eq ▸ Derives.subst q.val hq de.valid dd.valid⟩
        else none
      else none
    | .ind a => do
      let q ← forms[a]?
      guard (decide (32*q.cost+32 ≤ lim.maxSyntax))
      if hq : Theory.pa.permits q.val = true then
        if ha : q.val.arith = true then
          if e : q.val.inductionAx = p.val then
            return ⟨g.val,p.val,e ▸ Derives.ind q.val hq ha⟩
          else none
        else none
      else none
  else none

structure Accepted (target : Form) : Type where
  scopeOK : target.scoped 0 0 = true
  permitted : Theory.pa.permits target = true
  valid : Derives .pa [] target

-- Structural recursion over the remaining rows avoids the generated Array.forIn membership proof.
def foldRows (a : Array α) (step : β → α → Option β) : Nat → Nat → β → Option β
  | 0, _, b => some b
  | n+1, i, b => do
    let row ← a[i]?
    let b' ← step b row
    foldRows a step n (i+1) b'

-- IMPORTANT: the expected target is a separate externally pinned Form;
-- the packet cannot choose its own accepted theorem by modifying its root.
-- For a production parser, target syntax also needs a parsing/size budget.
def verify (lim : Limits) (target : Form) (packet : Packet) :
    Option (Accepted target) := do
  guard (decide (packet.terms.size ≤ lim.maxTermRows))
  guard (decide (packet.forms.size ≤ lim.maxFormRows))
  guard (decide (packet.contexts.size ≤ lim.maxContextRows))
  guard (decide (packet.proofs.size ≤ lim.maxProofRows))
  let terms ← foldRows packet.terms (fun out row => do return out.push (← readTerm lim out row)) packet.terms.size 0 #[]
  let forms ← foldRows packet.forms (fun out row => do return out.push (← readForm lim terms out row)) packet.forms.size 0 #[]
  let ctx ← foldRows packet.contexts (fun out row => do return out.push (← readCtx lim forms out row)) packet.contexts.size 0 #[]
  let prior ← foldRows packet.proofs (fun out row => do return out.push (← checkRow lim terms forms ctx out row)) packet.proofs.size 0 #[]
  if hs : target.scoped 0 0 = true then
    if hp : Theory.pa.permits target = true then
      let d ← reference prior packet.root [] target
      return ⟨hs,hp,d.valid⟩
    else none
  else none

def acceptCompressed (lim : Limits) (target : Form) (packet : Packet) : Bool :=
  (verify lim target packet).isSome

theorem acceptCompressed_correct {lim : Limits} {target : Form} {packet : Packet}
    (h : acceptCompressed lim target packet = true) : Derives .pa [] target := by
  unfold acceptCompressed at h
  cases e : verify lim target packet with
  | none => exact False.elim (Bool.noConfusion (e ▸ h))
  | some result => exact result.valid

theorem acceptCompressed_guards {lim : Limits} {target : Form} {packet : Packet}
    (h : acceptCompressed lim target packet = true) :
    target.scoped 0 0 = true ∧ Theory.pa.permits target = true := by
  unfold acceptCompressed at h
  cases e : verify lim target packet with
  | none => exact False.elim (Bool.noConfusion (e ▸ h))
  | some result => exact ⟨result.scopeOK,result.permitted⟩

#print axioms acceptCompressed_correct
#print axioms acceptCompressed_guards
#print axioms verify
#print axioms checkRow
#print axioms reference
#print axioms readCtx
end Peanis.Compressed
