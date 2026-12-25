import Peanis.Checked
import Peanis.Export
import Peanis.Interface
open Lean Peanis
namespace PeanisMeta.CheckedTests
def target : Peanis.Form := .eq .zero .zero
def certificate : Peanis.Proof := .law (.refl .zero)

run_cmd PeanisMeta.Checked.install ``target ``certificate `PeanisMeta.CheckedTests.verified
theorem exactVerified : Peanis.accept .pa target certificate = true := verified

run_cmd do
  for n in [``PeanisMeta.Checked.hypOk, ``PeanisMeta.Checked.lawOk, ``PeanisMeta.Checked.introOk,
    ``PeanisMeta.Checked.appOk, ``PeanisMeta.Checked.dneOk, ``PeanisMeta.Checked.genOk,
    ``PeanisMeta.Checked.specOk, ``PeanisMeta.Checked.substOk, ``PeanisMeta.Checked.indOk,
    ``PeanisMeta.Checked.acceptOk, ``verified, ``exactVerified] do
    unless (← collectAxioms n).isEmpty do throwError "unexpected axiom on {n}"

#eval show IO Unit from do
  unless (PeanisMeta.Checked.run .bot .hole).isNone &&
      (PeanisMeta.Checked.run .bot certificate).isNone &&
      (PeanisMeta.Checked.run target certificate).isSome do
    throw (IO.userError "certificate-specific generator accepts malformed proof")
  let names := ["verified","paProof","paSound","paConsistent","exportedNegative","exported"]
  let lines := String.intercalate "\n" (names.map fun n => "'Replay." ++ n ++ "' does not depend on any axioms") ++ "\n"
  unless Peanis.Interface.checkedReplayPassed 0 lines &&
      !Peanis.Interface.checkedReplayPassed 1 lines &&
      !Peanis.Interface.checkedReplayPassed 0 (lines ++ "unexpected") &&
      !Peanis.Interface.checkedReplayPassed 0 (lines.replace "'Replay.verified' does not depend on any axioms\n" "") &&
      !Peanis.Export.preferChecked certificate do
    throw (IO.userError "incorrect exact fast receipt policy")
  let selfParts := (Peanis.Export.sourceChecked target certificate).splitOn "\n\nnamespace Replay\n"
  let linkedParts := (Peanis.Export.sourceCheckedLinked target certificate).splitOn "\n\nnamespace Replay\n"
  unless selfParts.length == 2 && linkedParts.length == 2 &&
      selfParts.getLast? == linkedParts.getLast? do
    throw (IO.userError "linked and standalone verified proof bodies differ")

end PeanisMeta.CheckedTests
