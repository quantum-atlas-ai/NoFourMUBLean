import MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346

/-- Exact center and radius checks for mixed-projection row 0. -/
theorem row00 : rowOK 0 = true := by
  decide +kernel

/-- Exact center and radius checks for mixed-projection row 1. -/
theorem row01 : rowOK 1 = true := by
  decide +kernel

/-- Exact center and radius checks for mixed-projection row 2. -/
theorem row02 : rowOK 2 = true := by
  decide +kernel

end MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346
