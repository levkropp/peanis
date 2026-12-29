/-
Source-only direct parser for the measured relative-special PC4 variant.
This is the simpler optimized representation: no column dictionary required.
It decodes only shared typed rows and runs the same verified-by-construction
context-inferred checker. It never emits or expands a Peanis.Proof tree.
-/
import Peanis.DAG.Inferred
import Peanis.DAG.ByteMagic
namespace Peanis.Compressed.RelativeWire
open Peanis.Compressed
set_option genInjectivity false
set_option backward.match.sparseCases false

structure Cursor where
  pos : Nat
  formTerm : Nat := 0
  proofTerm : Nat := 0
  proofForm : Nat := 0

private abbrev Parser := StateT Cursor Option
private def reject : Parser α := fun _=>none
private def ok (b:Bool) : Parser Unit := if b then pure () else reject

private def varStep (b:ByteArray) : Nat→Nat→Nat→Nat→Bool→Option (Nat×Nat)
  | 0,_,_,_,_ => none
  | fuel+1,pos,acc,factor,cont => do
    let oct ← b[pos]?
    let x:=oct.toNat
    let v:=x%128
    let acc:=acc+factor*v
    if x<128 then
      if cont && v==0 then none else some (acc,pos+1)
    else varStep b fuel (pos+1) acc (factor*128) true

private def nat (lim:Limits)(b:ByteArray):Parser Nat := fun s=>do
  let (n,p) ← varStep b lim.maxVarintBytes s.pos 0 1 false
  return (n,{s with pos:=p})

-- Strict backward distance coding represents exactly one earlier row.
private def back (lim:Limits)(b:ByteArray)(i:Nat):Parser Nat := do
  let d ← nat lim b
  ok (decide (d<i))
  return i-1-d

inductive Predictor where | formTerm | proofTerm | proofForm
private def getPred (s:Cursor):Predictor→Nat
  | .formTerm=>s.formTerm
  | .proofTerm=>s.proofTerm
  | .proofForm=>s.proofForm
private def setPred (s:Cursor)(v:Nat):Predictor→Cursor
  | .formTerm=>{s with formTerm:=v}
  | .proofTerm=>{s with proofTerm:=v}
  | .proofForm=>{s with proofForm:=v}

-- Unsigned zigzag representation of exact signed reference delta; negative
-- underflow or out-of-pool indices reject before conversion to a row.
private def delta (lim:Limits)(b:ByteArray)(kind:Predictor)(bound:Nat):Parser Nat := do
  let z ← nat lim b
  let s ← get
  let prev:=getPred s kind
  let v ← if z%2==0 then pure (prev+z/2) else do
    let d:=z/2+1
    ok (decide (d≤prev))
    pure (prev-d)
  ok (decide (v<bound))
  set (setPred s v kind)
  return v

private def term (lim:Limits)(b:ByteArray)(i:Nat):Parser TermRow := do
  match ← nat lim b with
  | 0 => return .var (← nat lim b)
  | 1 => return .zero
  | 2 => return .succ (← back lim b i)
  | 3 => return .add (← back lim b i) (← back lim b i)
  | 4 => return .mul (← back lim b i) (← back lim b i)
  | 5 => do ok (decide (0<i));return .succ (i-1)
  | 6 => do let a ← back lim b i;return .add a a
  | 7 => do let a ← back lim b i;return .mul a a
  | _ => reject

private def form (lim:Limits)(b:ByteArray)(nt i:Nat)(canonicalBot:Bool):Parser FormRow := do
  let t:=delta lim b .formTerm nt
  match ← nat lim b with
  | 0 => return .bot
  | 1 => return .eq (← t) (← t)
  | 2 => return .imp (← back lim b i) (← back lim b i)
  | 3 => return .allN (← back lim b i)
  | 4 => do ok (decide (0<i));return .allN (i-1)
  | 5 => do ok (canonicalBot && decide (0<i));return .imp (← back lim b i) 0
  | 6 => do let a ← t;return .eq a a
  | _ => reject

private def law (lim:Limits)(b:ByteArray)(nt:Nat):Parser LawRow := do
  let t:=delta lim b .proofTerm nt
  match ← nat lim b with
  | 0 => return .refl (← t)
  | 1 => return .injective (← t) (← t)
  | 2 => return .nonzero (← t)
  | 3 => return .addZero (← t)
  | 4 => return .addSucc (← t) (← t)
  | 5 => return .mulZero (← t)
  | 6 => return .mulSucc (← t) (← t)
  | _ => reject

private def rule (lim:Limits)(b:ByteArray)(nt nf i:Nat):Parser Rule := do
  let t:=delta lim b .proofTerm nt
  let f:=delta lim b .proofForm nf
  let p:=back lim b i
  match ← nat lim b with
  | 0 => return .hyp
  | 1 => return .law (← law lim b nt)
  | 2 => return .intro (← p)
  | 3 => return .app (← f) (← p) (← p)
  | 4 => return .dne (← p)
  | 5 => return .genN (← p)
  | 6 => return .specN (← f) (← t) (← p)
  | 7 => return .subst (← f) (← t) (← t) (← p) (← p)
  | 8 => return .ind (← f)
  | _ => reject

private def rows (row : Nat → Array α → Parser α) : Nat → Nat → Array α → Parser (Array α)
  | 0, _, out => pure out
  | n+1, i, out => do
    let v ← row i out
    rows row n (i+1) (out.push v)

private def hasBot (fs : Array FormRow) : Bool :=
  match (fs[0]? : Option FormRow) with | some FormRow.bot => true | _ => false

def parse (lim:Limits)(b:ByteArray):Option InferredPacket := do
  Peanis.Compressed.guard (decide (b.size≤lim.maxPacketBytes))
  Peanis.Compressed.guard (headerByte b 0 80 && headerByte b 1 67 && headerByte b 2 52 && headerByte b 3 0)
  let action:Parser InferredPacket:=do
    let mode ← nat lim b
    ok (mode==1) -- relative-special only
    let nt ← nat lim b
    let nf ← nat lim b
    let nr ← nat lim b
    let root ← nat lim b
    let target ← nat lim b
    ok (decide (nt≤lim.maxTermRows) && decide (nf≤lim.maxFormRows) && decide (nr≤lim.maxProofRows))
    ok (decide (nt+nf+nr≤b.size) && decide (root<nr) && decide (target<nf))
    let ts ← rows (fun i _ => term lim b i) nt 0 #[]
    let fs ← rows (fun i out => form lim b nt i (hasBot out)) nf 0 #[]
    let rs ← rows (fun i _ => rule lim b nt nf i) nr 0 #[]
    return ⟨ts,fs,rs,root,target⟩
  let (packet,s) ← action.run ⟨4,0,0,0⟩
  Peanis.Compressed.guard (decide (s.pos=b.size))
  return packet

def acceptRelativeBytes (lim:Limits)(target:Peanis.Form)(b:ByteArray):Bool :=
  match parse lim b with
  | none=>false
  | some p=>acceptInferred lim target p

theorem acceptRelativeBytes_correct {lim:Limits}{target:Peanis.Form}{b:ByteArray}
    (h:acceptRelativeBytes lim target b=true):Peanis.Derives .pa [] target := by
  unfold acceptRelativeBytes at h
  cases e:parse lim b with
  | none=>exact False.elim (Bool.noConfusion (e ▸ h))
  | some p=>exact acceptInferred_correct (e ▸ h)

#print axioms acceptRelativeBytes_correct
#print axioms parse
end Peanis.Compressed.RelativeWire
