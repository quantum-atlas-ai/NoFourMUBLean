import MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346

/-- Exact center and radius checks for mixed-projection row 6. -/
theorem row06 : rowOK 6 = true := by
  decide +kernel

/-- Exact center and radius checks for mixed-projection row 7. -/
theorem row07 : rowOK 7 = true := by
  decide +kernel

/-- Exact center and radius checks for mixed-projection row 8. -/
theorem row08 : rowOK 8 = true := by
  decide +kernel

end MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346
