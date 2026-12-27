import Peanis.Protocol
import Peanis.Interface
import Tests.Self
import Tests.Direct
import Tests.DirectData
import Tests.Checked
import Tests.Combined
import Tests.DAG.InferredTests
import Tests.DAG.WireTests
import Tests.DAG.RelativeTests
import Tests.DAG.RuleTests
import Tests.DAG.CLI
import Tests.DAG.Audit

open Peanis Peanis.Protocol Lean

#eval show IO Unit from do
  let line := fun n => "'Replay." ++ n ++ "' does not depend on any axioms\r\n"
  let ordinary := line "exportedNegative" ++ line "exported"
  let receipts := line "objectChecked" ++ line "receiptChecked" ++ line "internalCertificate"
  let full := receipts ++ line "errorBound" ++ ordinary
  unless Interface.replayPassed 0 ordinary false false &&
      Interface.replayPassed 0 full true true &&
      !Interface.replayPassed 1 full true true &&
      !Interface.replayPassed 0 "" false false &&
      !Interface.replayPassed 0 (line "exported") false false &&
      !Interface.replayPassed 0 ("truncated " ++ ordinary) false false &&
      !Interface.replayPassed 0 (ordinary ++ receipts) true true &&
      !Interface.replayPassed 0 (ordinary ++ line "objectChecked") false true do
    throw (IO.userError "incomplete Lean audit accepted or complete audit rejected")

private def mustPass (input : String) : IO Unit := do
  let r ← IO.ofExcept (parse input)
  unless r.ok && r.issues.isEmpty do
    throw (IO.userError r.report.compress)
  -- Recheck the exported canonical goal under the original proof.
  let core ← IO.ofExcept (parse r.expanded.compress)
  unless core.ok && core.imports.isEmpty && decide (core.goal = r.goal ∧ core.mode = r.mode) do
    throw (IO.userError "expanded proof did not replay")
  let a ← IO.ofExcept ((← IO.ofExcept (Json.parse input)).getArr?)
  let replay ← IO.ofExcept (parse (Json.arr (a.set! 1 (formJson r.goal))).compress)
  unless replay.ok && decide (replay.goal = r.goal) do
    throw (IO.userError "goal did not round-trip")

private def mustFail (input reason : String) (path : Array Nat) : IO Unit := do
  let r ← IO.ofExcept (parse input)
  unless !r.ok && r.issues.size > 0 &&
      r.issues[0]!.getObjValD "reason" == toJson reason &&
      r.issues[0]!.getObjValD "path" == toJson path do
    throw (IO.userError r.report.compress)

#eval show IO Unit from do
  mustPass (include_str "Examples/zero_add.json")
  mustPass (include_str "Examples/library.json")
  mustPass (include_str "Examples/induction.json")
  let setProof ← IO.ofExcept (parse (include_str "Examples/conservation.json"))
  unless setProof.ok && !accept .pa setProof.goal setProof.cert do
    throw (IO.userError "the test needs a genuine second-order intermediate")
  let converted ← IO.ofExcept setProof.conserve
  unless converted.ok && decide (converted.mode = .pa ∧ converted.goal = setProof.goal) do
    throw (IO.userError "conservation must preserve the exact statement")
  mustPass converted.expanded.compress
  for reject in [include_str "Examples/multiples.json", include_str "Examples/forbidden.json",
      include_str "Examples/zero_add.json", r#"["aca0","bot","?"]"#] do
    let r ← IO.ofExcept (parse reject)
    if let .ok _ := r.conserve then throw (IO.userError "eliminated out-of-scope source")
  mustPass (include_str "Examples/rewrite.json")
  mustPass (include_str "Examples/polynomial.json")
  mustPass r#"["pa",["=",["*",4,3],12],"simp"]"#
  mustPass r#"["pa",["not",["=",["+",1,3],3]],"simp"]"#
  mustPass r#"["pa",["all",["=",["*",0,["v",0]],0]],"induction"]"#
  mustPass r#"["pa",["all",["all",["=",["*",["v",1],["v",0]],["*",["v",0],["v",1]]]]],"auto"]"#
  mustPass r#"["aca0",["allS",["all",["imp",["=",["v",0],0],["imp",["in",0,0],["in",["v",0],0]]]]],["genS",["gen",["intro",["rw",["v",0],0,"hyp","simp"]]]]]"#
  mustFail r#"["pa",["=",["+",1,2],4],"ring"]"# "different_normal_forms" #[2]
  mustFail r#"["pa",["=",0,1],"auto"]"# "different_normal_forms" #[2]
  mustFail r#"["pa",["=",0,0],["rw",2,1,"?","?"]]"# "rewrite_no_change" #[2]
  mustFail r#"["pa",["=",0,1],["rw",0,1,"rfl","rfl"]]"# "wrong_conclusion" #[2,3]
  mustFail r#"["aca0",["all",["allS",["=",0,0]]],"induction"]"#
    "expected_arithmetical_universal" #[2]
  let lib ← IO.ofExcept (catalog "")
  let rows ← IO.ofExcept ((lib.getObjValD "lemmas").getArr?)
  unless rows.size ≥ 112 do throw (IO.userError "incomplete arithmetic library")
  for row in rows do
    let name := row.getObjValD "name"
    mustPass (Json.arr #["pa", row.getObjValD "goal", .arr #["use", name]]).compress
  let reuse ← IO.ofExcept (parse
    r#"["pa",["=",["+",2,0],["+",2,0]],["trans",["+",0,2],["use","add_comm",2,0],["use","add_comm",0,2]]]"#)
  unless reuse.ok && reuse.imports == ["zero_add","succ_add","add_comm"] do
    throw (IO.userError "expected exactly one copy of each transitive dependency")
  mustPass r#"["pa",["all",["=",["+",1,["v",0]],["+",["v",0],1]]],["use","add_comm",1]]"#
  mustPass r#"["aca0",["allS",["=",["*",0,1],0]],["genS",["use","zero_mul",1]]]"#
  mustFail r#"["pa","bot",["use","missing"]]"# "unknown_or_forward_lemma" #[2]
  mustFail r#"["pa","bot",["use","add_comm",0,1]]"# "wrong_instance" #[2]
  mustFail r#"["pa","bot",["use","zero_add",0,1]]"# "too_many_arguments" #[2]
  mustFail r#"["pa","bot",["library",[["bad","bot",["use","bad"]]],"hyp"]]"#
    "unknown_or_forward_lemma" #[2,1,0,2]
  mustFail r#"["pa",["=",0,0],["library",[["bad","bot","?"]],"rfl"]]"# "hole" #[2,1,0,2]
  mustFail r#"["pa","bot",["library",[["a","bot",["use","b"]],["b","bot",["use","a"]]],"hyp"]]"#
    "unknown_or_forward_lemma" #[2,1,0,2]
  for invalid in [r#"["pa","bot",["library",[["add_comm","bot","?"]],"?"]]"#,
      r#"["pa","bot",["library",[["a","bot","?"],["a","bot","?"]],"?"]]"#,
      r#"["pa","bot",["library",[["a",["=",["v",0],0],"?"]],"?"]]"#,
      r#"["aca0","bot",["library",[["a",["allS","bot"],"?"]],"?"]]"#] do
    if let .ok _ := parse invalid then throw (IO.userError "invalid lemma header")
  mustPass (include_str "Examples/series_existence.json")
  mustPass (include_str "Examples/series_uniqueness.json")
  mustPass r#"["pa",["qeq",["q+",[1,0,1],[0,1,1]],[0,0,0]],"ring"]"#
  mustPass r#"["pa",["ceq",["c*",[0,0,1,0,0],[0,0,1,0,0]],[0,1,0,0,0]],["both","ring","ring"]]"#
  mustFail r#"["pa",["=",0,0],["obtainS","bot","?","?"]]"# "outside_pa" #[2]
  mustFail r#"["aca0","bot",["witnessS",0,"?"]]"# "expected_exS" #[2]
  mustPass (include_str "Examples/multiples.json")
  mustPass (include_str "Examples/divides_self.json")
  mustPass r#"["aca0",["allS",["all",["imp",["in",["v",0],0],["in",["v",0],0]]]],["genS",["gen",["intro","hyp"]]]]"#
  mustPass r#"["aca0",["allS",["imp",["allS",["in",0,0]],["in",0,0]]],["genS",["intro",["specS",["in",0,0],0,"hyp"]]]]"#
  mustPass r#"["pa",["=",["*",3,0],0],["mul0",3]]"#
  mustPass r#"["pa",["not",["=",1,0]],["nz",0]]"#
  mustPass r#"["pa",["imp",["=",1,2],["=",0,1]],["inj",0,1]]"#
  mustPass r#"["pa",["=",0,0],["dne",["intro",["mp",["=",0,0],"hyp","rfl"]]]]"#
  mustFail (include_str "Examples/holes.json") "hole" #[2,1]
  let holes ← IO.ofExcept (parse (include_str "Examples/holes.json"))
  unless holes.issues.size == 2 && holes.issues[1]!.getObjValD "path" == toJson #[2,2] &&
      holes.issues[1]!.getObjValD "context" == Json.arr #[formJson (.eq (.add .zero (.var 0)) (.var 0))] do
    throw (IO.userError "missing induction hypothesis")
  mustFail (include_str "Examples/forbidden.json") "set_quantifier_in_comprehension" #[2]
  mustFail (include_str "Examples/mertens.json") "hole" #[2]
  mustFail r#"["pa",["=",["v",0],["v",0]],"rfl"]"# "free_variable" #[1]
  mustFail r#"["pa",["=",0,1],"rfl"]"# "wrong_conclusion" #[2]
  mustFail r#"["pa","bot","hyp"]"# "missing_hypothesis" #[2]
  mustFail r#"["pa",["allS",["=",0,0]],["genS","rfl"]]"# "outside_pa" #[2]
  mustFail r#"["aca0",["all",["allS",["=",0,0]]],["induct","?","?"]]"#
    "set_quantifier_in_induction" #[2]
  for bad in ["", "null", "[]", r#"["pa",["=",256,256],"rfl"]"#,
      r#"["bogus","bot","?"]"#, r#"["pa",["=",["v",-1],0],"?"]"#] do
    if let .ok _ := parse bad then throw (IO.userError s!"unexpected parse {bad}")
