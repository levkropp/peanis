import Peanis.DAG.CLI
import Tests.DAG.RelativeTests
open Peanis Peanis.Protocol Lean
open Peanis.DAG.CLI

-- Compare every bounded accepted task's normalized target with the original
-- stock notation parser. The packet is neither needed nor consulted.
#eval show IO Unit from do
  let goals := ["[\"=\",0,0]", "[\"all\",[\"iff\",[\"le\",0,[\"v\",0]],[\"ex\",[\"lt\",[\"v\",1],[\"s\",[\"v\",0]]]]]]",
    "[\"=\",[\"pair\",2,3],[\"pair\",2,3]]", "[\"ind\",[\"=\",[\"v\",0],[\"v\",0]]]"]
  for text in goals do
    let expect ← IO.ofExcept (readForm (← IO.ofExcept (Json.parse text)))
    let (actual,_) ← IO.ofExcept (readTask {} ("[\"pa\","++text++",\"?\"]").toUTF8)
    unless decide (actual=expect) do throw (IO.userError "direct task normalized target mismatch")
  let bad := ["[\"aca0\",[\"=\",0,0],\"?\"]", "[\"pa\",[\"=\",0,0],\"rfl\"]", "[\"pa\",[\"=\",[\"v\",0],0],\"?\"]",
    "[\"pa\",[\"allS\",\"bot\"],\"?\"]", "[\"pa\",[\"=\",256,256],\"?\"]", "[\"pa\",\"mertens\",\"?\"]", "[invalid"]
  for text in bad do
    if let .ok _ := readTask {} text.toUTF8 then throw (IO.userError "bad direct task accepted")
  if let .ok _ := readTask {taskSyntax:=2} "[\"pa\",[\"=\",0,0],\"?\"]".toUTF8 then
    throw (IO.userError "task syntax cap ignored")
  if let .ok _ := readConfig "[\"peanis/direct-dag-limits/v1\",0,1,1,1,1,1,1,1,1,1,1,1,1]".toUTF8 then
    throw (IO.userError "zero/config cap ignored")
  if let .ok _ := readTask {taskDepth:=2} "[\"pa\",[\"all\",[\"=\",0,0]],\"?\"]".toUTF8 then
    throw (IO.userError "task JSON depth cap ignored")
