import Peanis.DAG.RelativeWire
import Tests.DAG.Tests
namespace Peanis.Compressed.Tests
open Peanis.Compressed.RelativeWire
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def goodRelative : ByteArray := ⟨#[80,67,52,0,1,1,4,4,3,1,1,0,6,0,2,0,0,2,1,0,0,2,0,2,0,1,0,0]⟩
def badRelativeTrailing : ByteArray := goodRelative.push 0
def badRelativeMode : ByteArray := ⟨#[80,67,52,0,127]⟩
-- Executable fixtures are tested independently from the universally stock-checked
-- soundness theorem. Native evaluation does not produce a proof of acceptance.
def fixtureResults : List Bool := [acceptRelativeBytes lim A goodRelative,
  !(acceptRelativeBytes lim A badRelativeTrailing),
  !(acceptRelativeBytes lim A badRelativeMode), !(acceptRelativeBytes lim AA goodRelative)]
#eval fixtureResults
#eval if fixtureResults.all id then () else panic! "relative fixture failure"
#print axioms acceptRelativeBytes_correct
end Peanis.Compressed.Tests
