/-
Source-only strict PI4 binary decoder. Input is an already byte-bounded
uncompressed packet (e.g. from the separately reviewed Brotli transport).
Canonical unsigned varints; no parser-driven proof elaborator or raw Lean.
-/
import Peanis.DAG.Inferred
import Peanis.DAG.ByteMagic
namespace Peanis.Compressed.Wire
open Peanis.Compressed
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxRecDepth 16384

private abbrev Parser := StateT Nat Option

-- All integer payloads bounded by byte count even before row validation.
-- Reject overlong/nonminimal encoding, truncation and continuation overflow.
private def varStep (b : ByteArray) :
    (fuel pos acc factor : Nat) → (continued : Bool) → Option (Nat × Nat)
  | 0, _, _, _, _ => none
  | fuel+1, pos, acc, factor, continued => do
    let octet ← b[pos]?
    let n := octet.toNat
    let digit := n % 128
    let acc := acc + factor*digit
    if n < 128 then
      if continued && digit == 0 then none else some (acc,pos+1)
    else varStep b fuel (pos+1) acc (factor*128) true

private def nat (lim : Limits) (b : ByteArray) : Parser Nat :=
  fun pos => varStep b lim.maxVarintBytes pos 0 1 false

private def reject : Parser α := fun _=>none
private def checked (b : Bool) : Parser Unit := if b then pure () else reject

private def readTermRow (lim : Limits) (b : ByteArray) : Parser TermRow := do
  let a := nat lim b
  match ← a with
  | 0 => return .var (← a)
  | 1 => return .zero
  | 2 => return .succ (← a)
  | 3 => return .add (← a) (← a)
  | 4 => return .mul (← a) (← a)
  | _ => reject

private def readFormRow (lim : Limits) (b : ByteArray) : Parser FormRow := do
  let a := nat lim b
  match ← a with
  | 0 => return .bot
  | 1 => return .eq (← a) (← a)
  | 2 => return .imp (← a) (← a)
  | 3 => return .allN (← a)
  | _ => reject

private def readLawRow (lim : Limits) (b : ByteArray) : Parser LawRow := do
  let a := nat lim b
  match ← a with
  | 0 => return .refl (← a)
  | 1 => return .injective (← a) (← a)
  | 2 => return .nonzero (← a)
  | 3 => return .addZero (← a)
  | 4 => return .addSucc (← a) (← a)
  | 5 => return .mulZero (← a)
  | 6 => return .mulSucc (← a) (← a)
  | _ => reject

private def readRule (lim : Limits) (b : ByteArray) : Parser Rule := do
  let a := nat lim b
  match ← a with
  | 0 => return .hyp
  | 1 => return .law (← readLawRow lim b)
  | 2 => return .intro (← a)
  | 3 => return .app (← a) (← a) (← a)
  | 4 => return .dne (← a)
  | 5 => return .genN (← a)
  | 6 => return .specN (← a) (← a) (← a)
  | 7 => return .subst (← a) (← a) (← a) (← a) (← a)
  | 8 => return .ind (← a)
  | _ => reject

private def rows (p : Parser α) : Nat → Array α → Parser (Array α)
  | 0, out => pure out
  | n+1, out => do rows p n (out.push (← p))

private def parsePI4 (lim : Limits) (b : ByteArray) : Option InferredPacket := do
  guard (decide (b.size ≤ lim.maxPacketBytes))
  guard (headerByte b 0 80 && headerByte b 1 73 && headerByte b 2 52 && headerByte b 3 0)
  let action : Parser InferredPacket := do
    let nt ← nat lim b
    let nf ← nat lim b
    let nr ← nat lim b
    let root ← nat lim b
    let target ← nat lim b
    checked (decide (nt ≤ lim.maxTermRows) && decide (nf ≤ lim.maxFormRows) &&
      decide (nr ≤ lim.maxProofRows))
    checked (decide (nt+nf+nr ≤ b.size))
    checked (decide (root < nr) && decide (target < nf))
    let ts ← rows (readTermRow lim b) nt #[]
    let fs ← rows (readFormRow lim b) nf #[]
    let rs ← rows (readRule lim b) nr #[]
    return ⟨ts,fs,rs,root,target⟩
  let (packet,pos) ← action.run 4
  guard (decide (pos = b.size))
  return packet

def acceptBytes (lim : Limits) (target : Peanis.Form) (b : ByteArray) : Bool :=
  match parsePI4 lim b with
  | none => false
  | some p => acceptInferred lim target p

-- The decoder is untrusted in mathematical meaning: arbitrary accepted bytes
-- still must produce a directly Derives-checked typed packet.
theorem acceptBytes_correct {lim : Limits} {target : Peanis.Form} {b : ByteArray}
    (h : acceptBytes lim target b = true) : Peanis.Derives .pa [] target := by
  unfold acceptBytes at h
  cases e : parsePI4 lim b with
  | none => exact False.elim (Bool.noConfusion (e ▸ h))
  | some p => exact acceptInferred_correct (e ▸ h)

#print axioms acceptBytes_correct
#print axioms parsePI4
end Peanis.Compressed.Wire
