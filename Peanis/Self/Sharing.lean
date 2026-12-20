import Peanis.Self.Computation
import Peanis.Sharing

namespace Peanis.Self
open Lean

private def receiptConstructor : String → Option Name
  | "n" => some ``Tree.num
  | "p" => some ``Tree.pair
  | op =>
    if Symbolic.names.contains op then some (.str `Peanis.Self.Computation op)
    else none

-- The expected type is a particular Runs judgment. The only available
-- constants construct tree data or apply a clause projected from program.
elab "peanis_receipt% " table:str : term =>
  Peanis.Export.readTable receiptConstructor table.getString

end Peanis.Self
