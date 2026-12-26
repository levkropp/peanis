import Encoder
import Peanis.Protocol

/-! Diagnostic legacy request adapter. The verified kernel boundary is the
actual expanded `Request.goal` and `Request.cert`; JSON parsing, expansion
and the filesystem are not covered by the new wire transport theorem. -/
open HOLPA.Wire

def writeBytes (path : String) (xs : List Nat) : IO Unit := do
  if !(xs.all (· < 256)) then throw (IO.userError "not byte-valued")
  let bytes : ByteArray := ⟨(xs.map UInt8.ofNat).toArray⟩
  IO.FS.writeBinFile path bytes
  let readback := (← IO.FS.readBinFile path).data.toList.map UInt8.toNat
  unless readback == xs do throw (IO.userError "wire readback mismatch")

def main (args : List String) : IO UInt32 := do
  let [taskPath, proofPath, outputStem] := args | do
    IO.eprintln "usage: EmitWire.lean AUTHORIZED_TASK.json CANDIDATE.json OUTPUT_PREFIX"
    return 2
  let authorized ← IO.ofExcept (Peanis.Protocol.parse (← IO.FS.readFile taskPath))
  let candidate ← IO.ofExcept (Peanis.Protocol.parse (← IO.FS.readFile proofPath))
  -- Independently supplied task identity, never authority chosen from the candidate.
  if authorized.mode != .pa || candidate.mode != .pa || authorized.goal != candidate.goal then
    IO.eprintln "task_mismatch"
    return 1
  let some (a,b) := encode authorized.goal candidate.goal candidate.cert | do
    IO.eprintln "unsupported_target_or_row_cap"
    return 1
  let accepted := Peanis.accept .pa candidate.goal candidate.cert
  unless candidate.issues.isEmpty && accepted && verifyGeneric (a++b) do
    IO.eprintln "rejected_primitive_certificate"
    return 1
  writeBytes (outputStem++".authority") a
  writeBytes (outputStem++".proof") b
  IO.FS.writeFile (outputStem++".expanded.json") candidate.expanded.compress
  IO.println s!"ACCEPTED STOCK AND WIRE; authority_bytes={a.length}; proof_bytes={b.length}; goal={Peanis.Protocol.formJson candidate.goal |>.compress}"
  return 0
