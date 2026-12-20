import Peanis.Self.Program

namespace Peanis.Self

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem well_scoped : checker.scoped 3 0 = true := by decide +kernel
theorem second_order : checker.firstOrder = false := by decide +kernel

end Peanis.Self
