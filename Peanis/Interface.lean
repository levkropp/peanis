import Lean.Data.Json

namespace Peanis.Interface
open Lean

def reference := include_str "../docs/interface.json"
def schema := include_str "../docs/request.schema.json"

/-- A normal exit alone does not confirm that Lean reached the requested
    declarations. Require a complete audit line for each expected result. -/
def replayPassed (exitCode : UInt32) (stdout : String) (estimate self : Bool) : Bool :=
  let names := ["exportedNegative","exported"] ++
    (if estimate then ["errorBound"] else []) ++
    (if self then ["receiptChecked","objectChecked","internalCertificate"] else [])
  let lines := (stdout.replace "\r\n" "\n").splitOn "\n"
  exitCode == 0 && names.all fun n =>
    lines.contains ("'Replay." ++ n ++ "' does not depend on any axioms")

def metadata : Json :=
  let j := (Json.parse reference).toOption.getD Json.null
  Json.mkObj [("name",j.getObjValD "name"),("version",j.getObjValD "version"),
    ("lean",j.getObjValD "lean"),("ok",true)]

def help : IO Unit := do
  let j ← IO.ofExcept (Json.parse reference)
  let version ← IO.ofExcept ((j.getObjValD "version").getStr?)
  IO.println s!"Peanis v{version}   •   peanis COMMAND"
  for row in (← IO.ofExcept ((j.getObjValD "commands").getArr?)) do
    let fields ← IO.ofExcept row.getArr?
    IO.println ("\n  " ++ (← IO.ofExcept fields[0]!.getStr?))
    IO.println ("    " ++ (← IO.ofExcept fields[1]!.getStr?))
  IO.println "\nThe default is serve. The task pins the expanded formula and theory."
end Peanis.Interface
