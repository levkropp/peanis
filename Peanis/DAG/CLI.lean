/- Direct primitive DAG CLI. The target is independently normalized from a
   bounded explicit PA task; packet decoding NEVER selects the target.
   JSON/file IO is not a new kernel certificate or a native-runtime theorem.
-/
import Peanis.Protocol
import Peanis.DAG.RelativeWire

namespace Peanis.DAG.CLI
open Lean Peanis Peanis.Protocol Peanis.Compressed
set_option genInjectivity false
set_option backward.match.sparseCases false

structure Config where
  limits : Limits := {maxPacketBytes := 64*1024*1024}
  taskBytes : Nat := 2*1024*1024
  taskDepth : Nat := 1024
  taskSyntax : Nat := 1000000

private def fail (msg : String) : Except String α := .error msg
private def bounded (n limit : Nat) : Except String Nat :=
  if n ≤ limit then .ok n else fail "resource_limit"

-- Exact cost upper bounds for the explicitly supported PA notation. All
-- terms/formula constructors used by readForm below are the stock ones.
-- No proof scripts, automation, estimates, self-reference or unbounded
-- syntactic macro expansion is invoked to read an external DAG target.
private def termCost (c : Config) : Nat → Json → Except String Nat
  | 0, _ => fail "task_depth"
  | d+1, j => do
    if let .ok n := j.getNat? then
      if n > 255 then fail "literal_bound" else bounded (n+1) c.taskSyntax
    else
      match args j with
      | [.str "v", i] => do
        let n ← i.getNat?
        let _ ← bounded n c.limits.maxVariable
        return 1
      | [.str "s", a] => bounded ((← termCost c d a)+1) c.taskSyntax
      | [.str "+", a,b] | [.str "*", a,b] =>
        bounded ((← termCost c d a)+(← termCost c d b)+1) c.taskSyntax
      | [.str "pair", a,b] =>
        bounded (3*(← termCost c d a)+2*(← termCost c d b)+4) c.taskSyntax
      | _ => fail "unsupported_task_term"

private def formCost (c : Config) : Nat → Json → Except String Nat
  | 0, _ => fail "task_depth"
  | d+1, j => do
    if j == .str "bot" then return 1
    else
      match args j with
      | [.str "=", a,b] => bounded ((← termCost c d a)+(← termCost c d b)+1) c.taskSyntax
      | [.str "le", a,b] => bounded ((← termCost c d a)+(← termCost c d b)+8) c.taskSyntax
      | [.str "lt", a,b] => bounded ((← termCost c d a)+(← termCost c d b)+9) c.taskSyntax
      | [.str "imp", a,b] => bounded ((← formCost c d a)+(← formCost c d b)+1) c.taskSyntax
      | [.str "and", a,b] => bounded ((← formCost c d a)+(← formCost c d b)+5) c.taskSyntax
      | [.str "iff", a,b] => bounded (2*((← formCost c d a)+(← formCost c d b))+7) c.taskSyntax
      | [.str "all", a] => bounded ((← formCost c d a)+1) c.taskSyntax
      | [.str "not", a] => bounded ((← formCost c d a)+2) c.taskSyntax
      | [.str "ex", a] => bounded ((← formCost c d a)+5) c.taskSyntax
      | [.str "ind", a] => bounded (32*(← formCost c d a)+32) c.taskSyntax
      | _ => fail "unsupported_task_formula"

-- Reject excessive lexical nesting before calling the JSON decoder. Quoted
-- braces/brackets and escaped quotes do not affect nesting. Json.parse
-- subsequently checks the exact grammar; this scan is only a resource guard.
def jsonDepth (data : ByteArray) (cap : Nat) : Bool := Id.run do
  let mut depth := 0
  let mut inString := false
  let mut escaped := false
  for b in data do
    let n := b.toNat
    if inString then
      if escaped then escaped := false
      else if n == 92 then escaped := true
      else if n == 34 then inString := false
    else if n == 34 then inString := true
    else if n == 91 || n == 123 then
      depth := depth+1
      if depth > cap then return false
    else if n == 93 || n == 125 then
      if depth == 0 then return false
      depth := depth-1
  return depth == 0 && !inString && !escaped

def readTask (c : Config) (raw : ByteArray) : Except String (Form × Nat) := do
  let _ ← bounded raw.size c.taskBytes
  unless jsonDepth raw c.taskDepth do fail "task_json_depth"
  let some txt := String.fromUTF8? raw | fail "task_utf8"
  let [.str "pa", formula, .str "?"] := args (← Json.parse txt)
    | fail "expected_explicit_pa_task_placeholder"
  let cost ← formCost c c.taskDepth formula
  let p ← readForm formula
  unless p.scoped 0 0 && Theory.pa.permits p do fail "task_not_closed_pa"
  return (p,cost)

-- A fixed versioned array (no ambiguity about missing/unknown keys). All
-- fields are positive and independently capped; there is no unlimited mode.
-- Bounds are policy settings, not a tight formal memory theorem.
def readConfig (raw : ByteArray) : Except String Config := do
  let _ ← bounded raw.size 4096
  unless jsonDepth raw 4 do fail "limits_json_depth"
  let some txt := String.fromUTF8? raw | fail "limits_utf8"
  let [.str "peanis/direct-dag-limits/v1", a,b,c,d,e,f,g,h,i,j,k,l,m] := args (← Json.parse txt)
    | fail "invalid_limits_schema"
  let field := fun (x : Json) (cap : Nat) => do
    let n ← x.getNat?
    if n == 0 then fail "zero_limit" else bounded n cap
  let lim : Limits := {
    maxPacketBytes := ← field a (64*1024*1024),
    maxTermRows := ← field b 1000000,
    maxFormRows := ← field c 1000000,
    maxProofRows := ← field d 1000000,
    maxCheckKeys := ← field e 2000000,
    maxDepth := ← field f 8192,
    maxVariable := ← field g 1000000,
    maxSyntax := ← field h 32000000,
    maxContextDepth := ← field i 100000,
    maxContextSyntax := ← field j 32000000 }
  let taskBytes ← field k (8*1024*1024)
  let taskDepth ← field l 2048
  let taskSyntax ← field m 1000000
  return ⟨lim,taskBytes,taskDepth,taskSyntax⟩

-- Read at most a bounded metadata-sized payload plus one byte. A changed,
-- short, growing or non-regular file rejects; never use readBinFile on an
-- unbounded input. Filesystem behavior is an external runtime boundary.
def readBounded (path : System.FilePath) (cap : Nat) : IO ByteArray := do
  let info ← path.metadata
  unless info.type == .file && info.byteSize.toNat ≤ cap do
    throw (IO.userError "not_a_bounded_regular_file")
  let handle ← IO.FS.Handle.mk path .read
  let data ← handle.read (info.byteSize.toNat+1).toUSize
  unless data.size == info.byteSize.toNat do throw (IO.userError "file_size_changed_or_short_read")
  return data

private def report (ok : Bool) (reason : String) (extra : List (String × Json) := []) : IO UInt32 := do
  -- Do not masquerade as an old stock replay receipt or advertise a native
  -- implementation correctness theorem; the verified theorem is over the
  -- pure typed byte checker and exact externally supplied Form only.
  IO.println (Json.mkObj ([ ("ok",toJson ok), ("kernel",toJson false),
    ("engine",Json.str "direct-dag-runtime"),
    ("format",Json.str "peanis/direct-dag/pc4-relative-special/v1"),
    ("reason",Json.str reason)] ++ extra)).compress
  return if ok then 0 else 1

def fileCheck (packetPath taskPath : String) (limitsPath : Option String := none) : IO UInt32 := do
  try
    let config ← match limitsPath with
      | none => pure ({} : Config)
      | some path => IO.ofExcept (readConfig (← readBounded path 4096))
    let task ← readBounded taskPath config.taskBytes
    let (target,cost) ← IO.ofExcept (readTask config task)
    let data ← readBounded packetPath config.limits.maxPacketBytes
    let extra := [("taskPinned",toJson true),("theory",Json.str "pa"),("targetCostUpperBound",toJson cost),("packetBytes",toJson data.size)]
    let some packet := Peanis.Compressed.RelativeWire.parse config.limits data
      | report false "malformed_or_bounded_packet" extra
    let some (_,keys) := verifyInferredStats config.limits target packet
      | report false "invalid_or_resource_limited" extra
    return ← report true "accepted" (extra ++ [("exactMemoKeys",toJson keys),("proofRows",toJson packet.rules.size)])
  catch e =>
    IO.println (Json.mkObj [("ok",false),("kernel",false),("engine","direct-dag-runtime"),("error",toString e)]).compress
    return 2

end Peanis.DAG.CLI
