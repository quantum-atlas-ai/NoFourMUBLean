import MUB6Joint.PilotBox.CubicBinding2346.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.CubicBinding2346

/-- Match all original cubic coefficients in projected output row 10. -/
theorem row10 : ∀ j, EntryMatches 10 j := by
  decide +kernel

end MUB6Joint.PilotBox.CubicBinding2346
