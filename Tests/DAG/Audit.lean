import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Peanis.DAG.Relations
import Peanis.DAG.Wire
import Peanis.DAG.RelativeWire
import Peanis.CompressedTransportDraft
import Tests.DAG.InferredTests
import Tests.DAG.WireTests
open Lean Peanis Peanis.Compressed

-- Fail the default stock suite rather than merely printing unexpected axioms.
run_cmd do
  let roots := [``headerByte, ``headerByte_correct, ``acceptCompressed_correct, ``acceptCompressed_guards, ``verify,
    ``acceptInferred_correct, ``acceptInferred_guards, ``verifyInferred, ``verifyInferredStats,
    ``acceptedOld, ``inferredOld, ``Peanis.Compressed.Wire.acceptBytes_correct,
    ``Peanis.Compressed.RelativeWire.acceptRelativeBytes_correct, ``Peanis.Compressed.RelativeWire.parse,
    ``Peanis.Compressed.Tests.checkedShared, ``Peanis.Compressed.Tests.checkedInferredShared,
    ``Peanis.Compressed.Tests.checkedBytes,
    ``Peanis.CompressedTransport.core_decode_accept_same, ``Peanis.CompressedTransport.core_accepted_derives]
  for n in roots do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "direct DAG/transport core root {n} depends on axioms {deps}"
  logInfo m!"Direct DAG and constructor transport core: {roots.length} named roots verified zero-axiom"
