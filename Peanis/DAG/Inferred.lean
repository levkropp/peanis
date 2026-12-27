/-
Source-only second candidate: context-inferred proof DAG checker.
No contexts/goals encoded per proof row; the pinned root target and each
primitive rule compute its exact child sequent. Memo reuse requires exact full
context and conclusion equality within the same proof-node bucket.
No Proof tree ever constructed; success evidence is erased at runtime.
-/
import Peanis.DAG.Compressed
namespace Peanis.Compressed
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

structure InferredPacket where
  terms : Array TermRow
  forms : Array FormRow
  rules : Array Rule
  root : Nat
  targetForm : Nat
  deriving Repr

-- One bucket per actual proof syntax node. A node can lawfully be checked
-- against multiple distinct sequents; the exact key is (node, full ordered
-- context, full conclusion). No hash-only equality is used.
structure Memo where
  buckets : Array (Array Checked)
  checks : Nat

def findChecked (g : List Form) (p : Form) : List Checked → Option (At g p)
  | [] => none
  | s::ss =>
    letI := decContext s.context g
    if hg : s.context = g then
      if hp : s.goal = p then
        some ⟨hg ▸ hp ▸ s.valid⟩
      else findChecked g p ss
    else findChecked g p ss

def memoFind (memo : Memo) (i : Nat) (g : List Form) (p : Form) : Option (At g p) := do
  let bucket ← memo.buckets[i]?
  findChecked g p bucket.toList

def memoStore (memo : Memo) (i : Nat) (g : List Form) (p : Form)
    (d : Derives .pa g p) : Option (At g p × Memo) := do
  let bucket ← memo.buckets[i]?
  let buckets := memo.buckets.set! i (bucket.push ⟨g,p,d⟩)
  return (⟨d⟩,{ memo with buckets })

-- Each cache miss consumes global budget, each recursive edge must point
-- strictly backward, and call depth is independently bounded. Expected
-- syntax costs are conservative expanded-node upper estimates; guards run
-- before any potentially expanding syntax substitution. Formula children and
-- context values use immutable sharing. There is no replay of a cached proof.
def infer (lim : Limits) (terms : Array SizedTerm) (forms : Array SizedForm)
    (rules : Array Rule) :
    (fuel : Nat) → (node : Nat) → (g : SizedCtx) → (p : SizedForm) →
    Memo → Option (At g.val p.val × Memo)
  | 0, _, _, _, _ => none
  | fuel+1, node, g, p, memo => do
    let r ← rules[node]?
    if let some d := memoFind memo node g.val p.val then
      return (d,memo)
    else
      guard (decide (memo.checks < lim.maxCheckKeys))
      guard (decide (g.depth ≤ lim.maxContextDepth))
      guard (decide (g.cost ≤ lim.maxContextSyntax))
      guard (decide (p.cost ≤ lim.maxSyntax))
      guard (Theory.pa.permits p.val)
      let m := {memo with checks:=memo.checks+1}
      -- Exact backward reference check: no self or forward reference.
      let recurse (child : Nat) (gg : SizedCtx) (pp : SizedForm) (mm : Memo) :=
        if child < node then infer lim terms forms rules fuel child gg pp mm else none
      let finish := fun (d : Derives .pa g.val p.val) (mm : Memo) =>
        memoStore mm node g.val p.val d
      match r with
      | .hyp =>
        letI := decHyp p.val g.val
        if h : p.val ∈ g.val then finish (.hyp h) m else none
      | .law raw => do
        let (l,cost) ← readLaw terms raw
        guard (decide (4*cost+8 ≤ lim.maxSyntax))
        if e : l.claim = p.val then finish (e ▸ Derives.law l) m else none
      | .intro body =>
        match e : p.val with
        | .imp a b => do
          guard (decide (g.depth+1 ≤ lim.maxContextDepth))
          guard (decide (g.cost+p.cost ≤ lim.maxContextSyntax))
          if ha : Theory.pa.permits a = true then
            let gg : SizedCtx := ⟨a::g.val,g.depth+1,g.cost+p.cost⟩
            let pp : SizedForm := ⟨b,p.cost⟩
            let (d,m') ← recurse body gg pp m
            finish (e.symm ▸ Derives.intro ha d.valid) m'
          else none
        | _ => none
      | .app a f x => do
        let q ← forms[a]?
        guard (decide (q.cost+p.cost+1 ≤ lim.maxSyntax))
        if ha : Theory.pa.permits q.val = true then
          let pf : SizedForm := ⟨.imp q.val p.val,q.cost+p.cost+1⟩
          let (df,m') ← recurse f g pf m
          let (dx,m'') ← recurse x g q m'
          finish (.app ha df.valid dx.valid) m''
        else none
      | .dne d => do
        guard (decide (p.cost+4 ≤ lim.maxSyntax))
        let pp : SizedForm := ⟨p.val.neg.neg,p.cost+4⟩
        let (dd,m') ← recurse d g pp m
        finish (.dne dd.valid) m'
      | .genN d =>
        match e : p.val with
        | .allN a => do
          -- Existing Form.upN preserves number of syntax constructors.
          let gg : SizedCtx := ⟨g.val.map Form.upN,g.depth,g.cost⟩
          let pp : SizedForm := ⟨a,p.cost⟩
          let (dd,m') ← recurse d gg pp m
          finish (e.symm ▸ Derives.genN dd.valid) m'
        | _ => none
      | .specN a t d => do
        let q ← forms[a]?
        let v ← terms[t]?
        guard (decide (q.cost*(v.cost+1)+1 ≤ lim.maxSyntax))
        if hq : Theory.pa.permits q.val = true then
          if e : q.val.atN v.val = p.val then
            let pp : SizedForm := ⟨.allN q.val,q.cost+1⟩
            let (dd,m') ← recurse d g pp m
            finish (e ▸ Derives.specN v.val hq dd.valid) m'
          else none
        else none
      | .subst a t u e d => do
        let q ← forms[a]?
        let x ← terms[t]?
        let y ← terms[u]?
        guard (decide (q.cost*(x.cost+y.cost+1)+x.cost+y.cost+1 ≤ lim.maxSyntax))
        if hq : Theory.pa.permits q.val = true then
          if eq : q.val.atN y.val = p.val then
            let ep : SizedForm := ⟨.eq x.val y.val,x.cost+y.cost+1⟩
            let dp : SizedForm := ⟨q.val.atN x.val,q.cost*(x.cost+1)⟩
            let (de,m') ← recurse e g ep m
            let (dd,m'') ← recurse d g dp m'
            finish (eq ▸ Derives.subst q.val hq de.valid dd.valid) m''
          else none
        else none
      | .ind a => do
        let q ← forms[a]?
        guard (decide (32*q.cost+32 ≤ lim.maxSyntax))
        if hq : Theory.pa.permits q.val = true then
          if ha : q.val.arith = true then
            if e : q.val.inductionAx = p.val then
              finish (e ▸ Derives.ind q.val hq ha) m
            else none
          else none
        else none

-- Check *all* rule payloads and reference bounds before inference, even if
-- unreachable from the declared root. No forward references or malformed
-- unneeded rows are silently accepted. Semantic validity of unused rows is
-- not claimed (they cannot affect the root derivation).
def validRuleRefs (terms forms : Nat) (node : Nat) : Rule → Bool
  | .hyp => true
  | .law l => match l with
    | .refl t | .nonzero t | .addZero t | .mulZero t => decide (t<terms)
    | .injective t u | .addSucc t u | .mulSucc t u => decide (t<terms) && decide (u<terms)
  | .intro d | .dne d | .genN d => decide (d<node)
  | .app a f x => decide (a<forms) && decide (f<node) && decide (x<node)
  | .specN a t d => decide (a<forms) && decide (t<terms) && decide (d<node)
  | .subst a t u e d => decide (a<forms) && decide (t<terms) && decide (u<terms) && decide (e<node) && decide (d<node)
  | .ind a => decide (a<forms)

def verifyInferredStats (lim : Limits) (target : Form) (packet : InferredPacket) :
    Option (Accepted target × Nat) := do
  guard (decide (packet.terms.size ≤ lim.maxTermRows))
  guard (decide (packet.forms.size ≤ lim.maxFormRows))
  guard (decide (packet.rules.size ≤ lim.maxProofRows))
  let terms ← foldRows packet.terms (fun out row => do return out.push (← readTerm lim out row)) packet.terms.size 0 #[]
  let forms ← foldRows packet.forms (fun out row => do return out.push (← readForm lim terms out row)) packet.forms.size 0 #[]
  let _ ← foldRows packet.rules (fun i row => do
    guard (validRuleRefs terms.size forms.size i row)
    return i+1) packet.rules.size 0 0
  let p ← forms[packet.targetForm]?
  if e : p.val = target then
    if hs : target.scoped 0 0 = true then
      if hp : Theory.pa.permits target = true then
        let mem : Memo := ⟨Array.replicate packet.rules.size #[],0⟩
        let n := min lim.maxDepth (packet.rules.size+1)
        let g : SizedCtx := ⟨[],0,0⟩
        let (d,stats) ← infer lim terms forms packet.rules n packet.root g p mem
        return (⟨hs,hp,e ▸ d.valid⟩,stats.checks)
      else none
    else none
  else none

def verifyInferred (lim : Limits) (target : Form) (packet : InferredPacket) : Option (Accepted target) := do
  let (cert,_) ← verifyInferredStats lim target packet
  return cert

def acceptInferred (lim : Limits) (target : Form) (packet : InferredPacket) : Bool :=
  (verifyInferred lim target packet).isSome

theorem acceptInferred_correct {lim : Limits} {target : Form} {packet : InferredPacket}
    (h : acceptInferred lim target packet = true) : Derives .pa [] target := by
  unfold acceptInferred at h
  cases e : verifyInferred lim target packet with
  | none => exact False.elim (Bool.noConfusion (e ▸ h))
  | some result => exact result.valid

theorem acceptInferred_guards {lim : Limits} {target : Form} {packet : InferredPacket}
    (h : acceptInferred lim target packet = true) :
    target.scoped 0 0 = true ∧ Theory.pa.permits target = true := by
  unfold acceptInferred at h
  cases e : verifyInferred lim target packet with
  | none => exact False.elim (Bool.noConfusion (e ▸ h))
  | some result => exact ⟨result.scopeOK,result.permitted⟩
#print axioms acceptInferred_correct
#print axioms acceptInferred_guards
#print axioms verifyInferred
#print axioms verifyInferredStats
end Peanis.Compressed
