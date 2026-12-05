import MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346

/-- Exact center and radius checks for mixed-projection row 3. -/
theorem row03 : rowOK 3 = true := by
  decide +kernel

/-- Exact center and radius checks for mixed-projection row 4. -/
theorem row04 : rowOK 4 = true := by
  decide +kernel

/-- Exact center and radius checks for mixed-projection row 5. -/
theorem row05 : rowOK 5 = true := by
  decide +kernel

end MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346
