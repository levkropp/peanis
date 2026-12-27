import Peanis.DAG.Wire
import Tests.DAG.Tests
namespace Peanis.Compressed.Tests
open Peanis.Compressed Peanis.Compressed.Wire

-- Actual canonical wire encoding of base with context-free rule rows.
def goodPI4 : ByteArray := ⟨#[80,73,52,0,1,3,4,3,0,1,1,0,0,2,0,0,2,0,1,0,2,0,2,1,1,0,0]⟩
def badTrailing : ByteArray := goodPI4.push 0
def badOverlong : ByteArray := ⟨#[80,73,52,0,129,0,3,4,3,0,1,1,0,0,2,0,0,2,0,1,0,2,0,2,1,1,0,0]⟩
def badTruncated : ByteArray := ⟨#[80,73,52,0,1,3,4,3,0,1]⟩
example : acceptBytes lim A goodPI4 = true := by decide
example : acceptBytes lim A badTrailing = false := by decide
example : acceptBytes lim A badOverlong = false := by decide
example : acceptBytes lim A badTruncated = false := by decide
example : acceptBytes lim AA goodPI4 = false := by decide
theorem checkedBytes : Peanis.Derives .pa [] A :=
  acceptBytes_correct (show acceptBytes lim A goodPI4=true from by decide)
#print axioms checkedBytes
end Peanis.Compressed.Tests
