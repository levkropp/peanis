import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Examples
import Peanis.Mertens
import Peanis.Translation
import Peanis.Conservation
import Peanis.Self.Internal
import Peanis.Self.Computation
import Peanis.Self.Export
import Peanis.Protocol

open Peanis
#print axioms check_correct
#print axioms check_complete
#print axioms accept_iff
#print axioms roundtrip
#print axioms negative_iff
#print axioms export_negative
#print axioms translation_iff
#print axioms export_correct
#print axioms sound
#print axioms consistent
#print axioms Conservation.transform
#print axioms Conservation.complete
#print axioms Conservation.correct
#print axioms accept_sound
#print axioms rejectsFalse
#print axioms Analysis.RatExpr.certified
#print axioms Analysis.ComplexExpr.certified
#print axioms ReplayBlock.exactness
#print axioms Self.agreement
#print axioms Self.accept_runs
#print axioms Self.no_junk
#print axioms Self.verify_iff
#print axioms Self.internal
#print axioms Examples.zero_add_nat
#print axioms Examples.multiples

open Lean in
run_cmd do
  for label in Self.Symbolic.names do
    let n := Name.str `Peanis.Self.Computation label
    unless (← getEnv).contains n do throwError "missing rule projection {n}"
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "{n} depends on {deps}"
  logInfo m!"Checked {Self.Symbolic.names.length} PeanisPeanis rule projections"
  for n in [``Self.checker, ``Self.well_scoped, ``Self.second_order, ``Self.finite_iff,
      ``Self.agreement, ``Self.ordinary, ``Self.check_runs, ``Self.accept_runs, ``Self.no_junk,
      ``Self.verify_iff, ``Self.verify, ``Self.sentence_closed, ``Self.sentence_iff, ``Self.internal,
      ``Conservation.transform, ``Conservation.total, ``Conservation.correct, ``negative_iff, ``export_negative,
      ``Conservation.complete, ``roundtrip, ``translation_iff, ``export_correct, ``check_correct, ``check_complete, ``accept_iff, ``sound, ``consistent,
      ``accept_sound, ``rejectsFalse, ``Analysis.RatExpr.certified, ``Analysis.ComplexExpr.certified,
      ``ReplayBlock.exactness, ``ReplayBlock.finish, ``ReplayBlock.link,
      ``Examples.zero_add_nat, ``Examples.multiples,
      ``Examples.copySet, ``Mertens.closed, ``Mertens.firstOrder] do
    let deps ← collectAxioms n
    unless deps.isEmpty do
      throwError "{n} depends on {deps}"

-- Check private helpers and generated declarations as well as the named
-- roots. The namespace filter excludes the Lean toolchain's own theorems.
open Lean in
set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (n,d) in env.constants do
    let name := privateToUserName n
    if Name.isPrefixOf `Peanis name || Name.isPrefixOf `Examples name then
      if let .axiomInfo _ := d then throwError "unexpected axiom {n}"
      if d.isTheorem then
        let deps ← collectAxioms n
        unless deps.isEmpty do throwError "{n} depends on {deps}"
        count := count + 1
  unless count > Self.Symbolic.names.length do throwError "missing theorem declarations"
  logInfo m!"Checked {count} project theorems with zero axiom dependencies"
