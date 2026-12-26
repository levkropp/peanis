import SharedWire

/-! Optional diagnostic entry point for the new direct canonical wire model.
The caller must separately authenticate the authority file against the intended
task. This is not the historical Peanis JSON CLI or a machine-code certificate. -/
open HOLPA.Wire
def main (args : List String) : IO UInt32 := do
  let [authorityPath,proofPath] := args | do
    IO.eprintln "usage: CheckWire.lean AUTHORITY_FILE PROOF_FILE"
    return 2
  let auth := (←IO.FS.readBinFile authorityPath).data.toList.map UInt8.toNat
  let proof := (←IO.FS.readBinFile proofPath).data.toList.map UInt8.toNat
  let some expected := parseTargetStream auth | do
    IO.println "REJECT-PA-REFERENCE-1"
    return 1
  let reference := verifyAgainst expected proof
  let native := stockVerifyAgainst expected proof
  if reference && native then
    IO.println "ACCEPT-PA-REFERENCE-1"
    return 0
  else
    IO.println "REJECT-PA-REFERENCE-1"
    return 1
