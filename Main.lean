import Peanis.Protocol
import Peanis.DAG.CLI
import Peanis.Interface
import Peanis.Self.Export

open Lean Peanis.Protocol

/-- Keep stock replay on the same official compiler as this executable, even
when Elan would otherwise choose the default toolchain in the checkout. -/
private def replayToolchainEnv : Array (String × Option String) :=
  #[("ELAN_TOOLCHAIN", some ("leanprover/lean4:v" ++ Lean.versionStringCore))]

def replay (src : String) (r : Request) (self : Option Json := none) : IO Bool := do
  let result ← IO.Process.output { cmd := "lake", args := #["env", "lean", "--stdin"], env := replayToolchainEnv } src
  let ok := Peanis.Interface.replayPassed result.exitCode result.stdout r.estimate.isSome self.isSome
  let extra := self.toList.map (fun info => ("self",info))
  IO.println (Json.mkObj (([("ok", ok), ("kernel", ok), ("checked", r.report),
    ("stdout", result.stdout), ("stderr", result.stderr)] : List (String × Json)) ++ extra)).compress
  return ok

def directSupported (r : Request) : Bool :=
  r.mode == Peanis.Theory.pa && r.estimate.isNone

/-- Experimental optional mode, still official stock Lean. If direct source
is unsupported or fails any stock theorem/audit, the old stock replay is
attempted before success is reported. Exactly one JSON response. -/
def replayDirect (r : Request) : IO Bool := do
  let mut directFailure : Option Json := none
  if directSupported r then
    let result ← IO.Process.output {cmd := "lake",args := #["env","lean","-M","4096","-T","10000000","--stdin"], env := replayToolchainEnv}
      (Peanis.Export.sourceDirect r.goal r.cert)
    let ok := Peanis.Interface.directReplayPassed result.exitCode result.stdout
    if ok then
      IO.println (Json.mkObj [("ok",true),("kernel",true),("engine","direct-stock"),("receiptSchema","peanis/direct-pa/v1"),("verifiedBool",false),
        ("taskPinned",true),("normalizedGoal",formJson r.goal),("checked",r.report),("stdout",result.stdout),("stderr",result.stderr)]).compress
      return true
    directFailure := some (Json.mkObj [("stdout",result.stdout),("stderr",result.stderr),("exit",toJson result.exitCode.toNat)])
  let result ← IO.Process.output {cmd := "lake",args := #["env","lean","-M","4096","-T","10000000","--stdin"], env := replayToolchainEnv} r.source
  let ok := Peanis.Interface.replayPassed result.exitCode result.stdout r.estimate.isSome false
  let extra := directFailure.toList.map fun failure => ("directFailure",failure)
  IO.println (Json.mkObj (([("ok",ok),("kernel",ok),("engine","legacy-stock-fallback"),("receiptSchema","peanis/legacy/v0"),("verifiedBool",ok),
    ("taskPinned",true),("normalizedGoal",formJson r.goal),("checked",r.report),("stdout",result.stdout),("stderr",result.stderr)] : List (String × Json)) ++ extra)).compress
  return ok

/-- Explicit hybrid receipt path: small proofs and unsupported modes keep
the legacy exporter; larger PA proofs use the exact certificate proof.
A failed fast attempt falls back to an independently checked legacy
receipt, with the correct emit command recorded for its actual schema. -/
def replayChecked (r : Request) (force : Bool) (emitSource : Bool := false) : IO Bool := do
  let useChecked := directSupported r && (force || Peanis.Export.preferChecked r.cert)
  let mut checkedFailure : Option Json := none
  if useChecked then
    let (linked, standalone) := if emitSource then
        let (linked, standalone) := Peanis.Export.sourceCheckedPair r.goal r.cert
        (linked, some standalone)
      else (Peanis.Export.sourceCheckedLinked r.goal r.cert, none)
    let result ← IO.Process.output {cmd := "lake",args := #["env","lean","-M","4096","-T","10000000","--stdin"], env := replayToolchainEnv}
      linked
    let ok := Peanis.Interface.checkedReplayPassed result.exitCode result.stdout && result.stderr.isEmpty
    if ok then
      let extra := standalone.toList.map fun src => ("emittedSource",Json.str src)
      IO.println (Json.mkObj (([("ok",true),("kernel",true),("engine","certificate-stock"),("receiptSchema","peanis/checked-pa/v1"),("verifiedBool",true),
        ("emitCommand","emit-checked"),("verificationSource","linked-stock-v1"),("taskPinned",true),("normalizedGoal",formJson r.goal),("checked",r.report),("stdout",result.stdout),("stderr",result.stderr)] : List (String × Json)) ++ extra)).compress
      return true
    checkedFailure := some (Json.mkObj [("stdout",result.stdout),("stderr",result.stderr),("exit",toJson result.exitCode.toNat)])
  let src := r.source
  let result ← IO.Process.output {cmd := "lake",args := #["env","lean","-M","4096","-T","10000000","--stdin"], env := replayToolchainEnv} src
  let ok := Peanis.Interface.replayPassed result.exitCode result.stdout r.estimate.isSome false
  let engine := if directSupported r && !useChecked then "legacy-stock-small" else "legacy-stock-fallback"
  let extra := checkedFailure.toList.map fun failure => ("checkedFailure",failure)
  let extra := if emitSource && ok then extra ++ [("emittedSource",Json.str src)] else extra
  IO.println (Json.mkObj (([("ok",ok),("kernel",ok),("engine",engine),("receiptSchema","peanis/legacy/v0"),("verifiedBool",ok),
    ("emitCommand","emit"),("taskPinned",true),("normalizedGoal",formJson r.goal),("checked",r.report),("stdout",result.stdout),("stderr",result.stderr)] : List (String × Json)) ++ extra)).compress
  return ok

def runSelf (cmd : String) (r : Request) : IO Bool := do
  let run ← IO.ofExcept (Peanis.Self.Execute.execute r.mode r.goal r.cert)
  let agrees := r.ok == run.accepted
  let info := Json.mkObj [("agreement",agrees),("accepted",run.accepted),
    ("objectTheory","aca0"),("steps",run.run.entries.size),("cacheHits",run.run.hits)]
  unless agrees do
    IO.println (Json.mkObj [("ok",false),("error","self_disagreement"),
      ("checked",r.report),("self",info)]).compress
    return false
  if cmd == "self" || !r.ok then
    IO.println (Json.mkObj [("ok",r.ok),("checked",r.report),("self",info)]).compress
    return r.ok
  if cmd == "reflect" then
    let request ← IO.ofExcept (reflectRequest r.mode r.goal r.cert run)
    let reflected ← IO.ofExcept (parse request.compress)
    unless reflected.mode == Peanis.Theory.aca0 && reflected.ok &&
        decide (reflected.goal = Peanis.Self.sentence r.mode r.goal r.cert) do
      throw (IO.userError "object replay failed to match its input")
    IO.println request.compress
    return true
  let src ← IO.ofExcept (Peanis.Self.Export.source r.mode r.goal r.cert run r.estimate)
  if cmd == "self-emit" then
    IO.print src
    return true
  replay src r (some info)

def showChecker (full : Bool) : IO UInt32 := do
  if full then
    IO.println (formJson Peanis.Self.checker).compress
  else
    let clauses ← IO.ofExcept (Json.parse checkerJson)
    IO.println (Json.mkObj [("ok",true),("theory","aca0"),
      ("numberSlots",arr ["proof","formula","theory"]),("setSlots",0),
      ("rules",clauses),("predicates",toJson Peanis.Self.Symbolic.predicates),
      ("totalClauses",Peanis.Self.Symbolic.names.length)]).compress
  return 0

def respond (s : String) (cmd : String) (task : Option String := none) : IO Bool := do
  if ["verify-direct","emit-direct","verify-fast","emit-fast","verify-checked","emit-checked","verify-emit-checked"].contains cmd && task.isNone then
    IO.println (Json.mkObj [("ok",false),("error","task_required")]).compress
    return false
  match parse s with
  | .error msg =>
    IO.println (Json.mkObj [("ok", false), ("error", msg)]).compress
    return false
  | .ok r =>
    if let some path := task then
      match parse (← IO.FS.readFile path) with
      | .error e => throw (IO.userError s!"invalid task file: {e}")
      | .ok pinned =>
        let targetMode := if cmd == "conserve" then Peanis.Theory.pa else r.mode
        if targetMode ≠ pinned.mode || r.goal ≠ pinned.goal then
          IO.println (Json.mkObj [("ok", false), ("error", "task_mismatch")]).compress
          return false
    if ["self","self-emit","self-verify","reflect"].contains cmd then return ← runSelf cmd r
    if cmd == "conserve" then
      match r.conserve with
      | .ok pa =>
        IO.println pa.expanded.compress
        return true
      | .error msg =>
        IO.println (Json.mkObj [("ok", false), ("error", msg), ("source", r.report)]).compress
        return false
    if cmd == "expand" && r.ok then IO.println r.expanded.compress
    else if cmd == "emit" && r.ok then IO.print r.source
    else if cmd == "verify" && r.ok then return ← replay r.source r
    else if cmd == "emit-direct" && r.ok then
      IO.print (if directSupported r then Peanis.Export.sourceDirect r.goal r.cert
        else "-- Direct stock mode unsupported; legacy fallback.\n" ++ r.source)
    else if cmd == "verify-direct" && r.ok then return ← replayDirect r
    else if ["verify-fast","verify-checked"].contains cmd && r.ok then return ← replayChecked r (cmd == "verify-checked")
    else if cmd == "verify-emit-checked" && r.ok then return ← replayChecked r true true
    else if ["emit-fast","emit-checked"].contains cmd && r.ok then
      IO.print (if directSupported r && (cmd == "emit-checked" || Peanis.Export.preferChecked r.cert) then
        Peanis.Export.sourceChecked r.goal r.cert else r.source)
    else IO.println r.report.compress
    return r.ok

def fileRequest (cmd path : String) (task : Option String := none) : IO UInt32 := do
  try
    return if ← respond (← IO.FS.readFile path) cmd task then 0 else 1
  catch e =>
    IO.println (Json.mkObj [("ok", false), ("error", toString e)]).compress
    return 2

def showResult (value : Except String Json) : IO UInt32 := do
  match value with
  | .ok info =>
    IO.println info.compress
    return 0
  | .error e =>
    IO.println (Json.mkObj [("ok", false), ("error", e)]).compress
    return 1

/-- Bounded compressed storage transport. No changes to `respond`, parsing,
    task pins, checker, emitter or stock replay. Child stdout/stderr inherited
    byte-for-byte, and the child exit code returned unchanged. -/
def compressedTransport (args : List String) : IO UInt32 := do
  try
    let exe ← IO.appPath
    let some root := exe.parent >>= (·.parent) >>= (·.parent) >>= (·.parent)
      | throw (IO.userError "cannot locate Peanis checkout for compressed transport")
    let script := root / "scripts" / "compressed-proof-cli.mjs"
    let child ← IO.Process.spawn {cmd := "node", args := (#[script.toString, exe.toString] ++ args.toArray), stdin := .null, stdout := .inherit, stderr := .inherit}
    child.wait
  catch e =>
    IO.println (Json.mkObj [("ok",false),("error",toString e)]).compress
    return 2

def directDAGTransport (args : List String) : IO UInt32 := do
  try
    let exe ← IO.appPath
    let some root := exe.parent >>= (·.parent) >>= (·.parent) >>= (·.parent)
      | throw (IO.userError "cannot locate Peanis checkout for direct DAG transport")
    let script := root / "scripts" / "direct-dag-cli.mjs"
    let child ← IO.Process.spawn {cmd := "node", args := (#[script.toString, exe.toString] ++ args.toArray), stdin := .null, stdout := .inherit, stderr := .inherit}
    child.wait
  catch e =>
    IO.println (Json.mkObj [("ok",false),("kernel",false),("engine","direct-dag-runtime"),("error",toString e)]).compress
    return 2

def main (args : List String) : IO UInt32 := do
  if ["encode-dag","dag-compress","check-dag-packed"].contains (args.headD "") then
    return ← directDAGTransport args
  if args.headD "" == "check-dag" then
    match args with
    | [_, packet, task] => return ← Peanis.DAG.CLI.fileCheck packet task
    | [_, packet, task, limits] => return ← Peanis.DAG.CLI.fileCheck packet task (some limits)
    | _ => IO.println "{\"ok\":false,\"error\":\"expected_check_dag_packet_task_optional_limits\"}"; return 2
  if ["compressed-pack", "compressed-unpack", "check-compressed", "verify-compressed", "verify-emit-checked-compressed"].contains (args.headD "") then
    return ← compressedTransport args
  match args with
  | ["checker"] => showChecker false
  | ["checker","form"] => showChecker true
  | ["version"] | ["--version"] => IO.println Peanis.Interface.metadata.compress; return 0
  | ["help"] | ["--help"] | ["-h"] => Peanis.Interface.help; return 0
  | ["schema"] => IO.print Peanis.Interface.schema; return 0
  | ["reference"] => IO.print Peanis.Interface.reference; return 0
  | ["library"] => showResult (catalog "")
  | ["library-index"] => showResult (catalog "" true)
  | ["library", query] => showResult (catalog query)
  | ["specialize", name, raw] => showResult (describeInstance name raw)
  | [] | ["serve"] =>
    let input ← IO.getStdin
    repeat
      let line ← input.getLine
      if line.isEmpty then break
      discard <| respond line "check"
      (← IO.getStdout).flush
    return 0
  | [cmd, path, _] | [cmd, path] =>
    if ["self","self-verify","self-emit","reflect","verify","conserve","check","expand","emit","verify-direct","emit-direct","verify-fast","emit-fast","verify-checked","emit-checked","verify-emit-checked"].contains cmd then
      fileRequest cmd path args[2]?
    else
      IO.eprintln "unknown command"
      return 2
  | _ =>
    IO.eprintln "Run peanis help for usage."
    return 2
