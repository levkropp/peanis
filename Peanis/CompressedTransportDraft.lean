import Peanis.Protocol
import Peanis.Correctness

namespace Peanis.CompressedTransport

/-- Proposed transport boundary only. An implementation may decode bytes by
    any bounded lossless transport codec; decoded text goes through the same
    exact parser and PA checker, never a separate acceptance rule. -/
def checkedRequest (decode : ByteArray → Except String String) (wire : ByteArray) :
    Except String Protocol.Request := do
  let raw ← decode wire
  Protocol.parse raw

def accepts (decode : ByteArray → Except String String) (wire : ByteArray) : Bool :=
  match checkedRequest decode wire with
  | .error _ => false
  | .ok request => request.ok

/-- Exact decoded text equality gives the very same Request, including goal,
    certificate and the automation/linking behavior. Hashes are not used as a
    substitute for actual equality. -/
theorem transport_parse_same (decode : ByteArray → Except String String)
    (wire : ByteArray) (raw : String) (h : decode wire = .ok raw) :
    checkedRequest decode wire = Protocol.parse raw := by
  exact congrArg (fun x : Except String String => x >>= Protocol.parse) h

/-- Once the original parser accepts exactly its decoded input, unchanged PA
    acceptance implies actual derivability (not merely transport integrity).
    Task-pinning must separately compare the unchanged Request.goal/mode with
    the original task, as stock Main.respond already does. -/
theorem accepted_pa_derives (r : Protocol.Request) (hmode : r.mode = .pa)
    (hok : r.ok = true) :
    r.goal.scoped 0 0 ∧ r.goal.firstOrder ∧ Derives .pa [] r.goal := by
  have H : accept r.mode r.goal r.cert := hok
  have h := (accept_iff (m := r.mode) (p := r.goal)).mp ⟨r.cert, H⟩
  rw [hmode] at h
  exact h

/-- Explicitly connect decoded, parsed, original goal identity to the PA
    derivation. The external legacy proof hash is a storage integrity check,
    not a logical premise. -/
theorem accepted_transport_pa (decode : ByteArray → Except String String)
    (wire : ByteArray) (raw : String) (r : Protocol.Request) (target : Form)
    (hdecode : decode wire = .ok raw) (hparse : Protocol.parse raw = .ok r)
    (hmode : r.mode = .pa) (hgoal : r.goal = target)
    (hok : accepts decode wire = true) :
    target.scoped 0 0 ∧ target.firstOrder ∧ Derives .pa [] target := by
  have h := transport_parse_same decode wire raw hdecode
  have hr : checkedRequest decode wire = .ok r := h.trans hparse
  have hOK : r.ok = true := by
    unfold accepts at hok
    rw [hr] at hok
    exact hok
  have hd := accepted_pa_derives r hmode hOK
  rw [hgoal] at hd
  exact hd

/-- The primitive PA boundary does not mention Lean.Json or Request (whose
    host type has existing standard axioms). The result is actual axiom-free
    PA derivability, conditional only on an exact decoded constructor Proof
    and its unchanged Boolean checker acceptance, not on any native codec
    correctness or hash injectivity. -/
def acceptsCore (decode : ByteArray → Option Proof) (wire : ByteArray) (target : Form) : Bool :=
  match decode wire with
  | none => false
  | some cert => accept .pa target cert

theorem core_decode_accept_same (decode : ByteArray → Option Proof)
    (wire : ByteArray) (cert : Proof) (target : Form) (h : decode wire = some cert) :
    acceptsCore decode wire target = accept .pa target cert :=
  congrArg (fun x : Option Proof => match x with | none => false | some d => accept .pa target d) h

theorem core_accepted_derives (decode : ByteArray → Option Proof)
    (wire : ByteArray) (cert : Proof) (target : Form) (hdecode : decode wire = some cert)
    (hok : acceptsCore decode wire target = true) :
    target.scoped 0 0 ∧ target.firstOrder ∧ Derives .pa [] target :=
  (accept_iff (m := .pa) (p := target)).mp ⟨cert,(core_decode_accept_same decode wire cert target hdecode).symm.trans hok⟩

end Peanis.CompressedTransport

#print axioms Peanis.CompressedTransport.transport_parse_same
#print axioms Peanis.CompressedTransport.accepted_pa_derives

#print axioms Peanis.CompressedTransport.accepted_transport_pa

#print axioms Peanis.CompressedTransport.core_decode_accept_same
#print axioms Peanis.CompressedTransport.core_accepted_derives
