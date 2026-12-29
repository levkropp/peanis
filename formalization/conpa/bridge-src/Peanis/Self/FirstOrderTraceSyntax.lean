import Peanis.Self.FirstOrderTrace
namespace Peanis.Self.FirstOrderTrace
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

theorem programRuleCount : ruleList.length = 127 := by decide +kernel
theorem programBindWidth : bindWidth = 9 := by decide +kernel
theorem programPremWidth : premWidth = 14 := by decide +kernel
theorem programRowWidth : rowWidth = 26 := by decide +kernel

theorem traceOpen_scoped : Formula.traceOpen.scoped 6 0 = true := by decide +kernel
theorem traceOpen_firstOrder : Formula.traceOpen.firstOrder = true := by decide +kernel
theorem conPA_scoped : Formula.conPA.scoped 0 0 = true := by decide +kernel
theorem conPA_firstOrder : Formula.conPA.firstOrder = true := by decide +kernel
end Peanis.Self.FirstOrderTrace
#print axioms Peanis.Self.FirstOrderTrace.programRuleCount
#print axioms Peanis.Self.FirstOrderTrace.programBindWidth
#print axioms Peanis.Self.FirstOrderTrace.programPremWidth
#print axioms Peanis.Self.FirstOrderTrace.programRowWidth
#print axioms Peanis.Self.FirstOrderTrace.traceOpen_scoped
#print axioms Peanis.Self.FirstOrderTrace.traceOpen_firstOrder
#print axioms Peanis.Self.FirstOrderTrace.conPA_scoped
#print axioms Peanis.Self.FirstOrderTrace.conPA_firstOrder
