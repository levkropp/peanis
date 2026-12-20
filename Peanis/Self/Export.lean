import Peanis.Export
import Peanis.Self.Execute
import Peanis.Self.Sharing

namespace Peanis.Self.Export
open Peanis.Export

private def tree : Tree → Share
  | .num n => node "n" ["n" ++ toString n]
  | .pair a b => do node "p" [← tree a,← tree b]

private def shareRun (rows : Array Execute.Entry) : Share := do
  let mut keys := #[]
  for row in rows do
    let mut inputs := #[]
    for x in row.params do inputs := inputs.push (← tree x)
    for i in row.deps do inputs := inputs.push keys[i]!
    let key ← node row.name inputs.toList
    keys := keys.push key
  return keys.back!

-- Include only the program, its proof and the receipt checker. Search is
-- absent. A reader needs the stock Lean toolchain and the emitted file.
private def support := "\n\n" ++ String.intercalate "\n\n" ([
  include_str "Coding.lean",
  include_str "Horn.lean", include_str "Finite.lean",
  include_str "Substitution.lean", include_str "Encoding.lean",
  include_str "Program.lean", include_str "Scope.lean",
  include_str "Relations.lean", include_str "Lift.lean",
  include_str "Realize.lean", include_str "Sound.lean",
  include_str "Complete.lean", include_str "../Self.lean",
  include_str "../Conservation/Substitution.lean", include_str "Terms.lean",
  include_str "Represent.lean", include_str "Internal.lean",
  include_str "Receipt.lean", include_str "Computation.lean", include_str "Sharing.lean"].map inlineModule)

def source (m : Theory) (p : Form) (d : Proof) (run : Execute.Result)
    (estimate : Option Analysis.Estimate := none) : Except String String := do
  let some root := run.root | throw "missing successful computation"
  unless root+1 == run.run.entries.size do throw "receipt root is not last"
  let (key,table) := (shareRun run.run.entries).run {}
  unless key == toString (table.rows.size-1) do throw "invalid receipt root"
  let mText := toString (repr m)
  let evidence :=
    "theorem receiptChecked : Peanis.Self.Runs Peanis.Self.program Peanis.Self.seed\n" ++
    "    Peanis.Self.question.symbol (Peanis.Self.request " ++ mText ++
    " target certificate) :=\n  peanis_receipt% \"" ++
    String.intercalate "\n" table.rows.toList ++ "\"\n" ++
    "theorem receiptExists : ∃ w, Peanis.Self.verify " ++ mText ++ " target certificate w = true :=\n" ++
    "  (Peanis.Self.receipts_iff _ _ _ _).mpr receiptChecked\n" ++
    "theorem viaReceipt : Peanis.accept " ++ mText ++ " target certificate :=\n" ++
    "  (Peanis.Self.verify_iff _ _ _).mp receiptExists\n" ++
    "theorem objectChecked : Peanis.Holds (Peanis.Self.input Peanis.emptyEnv " ++
    mText ++ " target certificate) Peanis.Self.checker :=\n" ++
    "  (Peanis.Self.agreement _ _ _ _).mpr viaReceipt\n" ++
    "theorem internalCertificate : ∃ w, Peanis.accept .aca0 (Peanis.Self.sentence " ++
    mText ++ " target certificate) w = true :=\n  (Peanis.Self.internal _ _ _).mpr viaReceipt\n" ++
    "#print axioms receiptChecked\n#print axioms objectChecked\n#print axioms internalCertificate\n" ++
    "open Lean in\nrun_cmd do\n  for n in [``receiptChecked,``objectChecked,``viaReceipt,``internalCertificate] do\n" ++
    "    let deps ← collectAxioms n\n    unless deps.isEmpty do throwError \"unexpected axioms {deps}\"\n"
  return sourceWith m p d support evidence estimate

end Peanis.Self.Export
