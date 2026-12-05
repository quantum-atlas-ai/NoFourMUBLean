import MUB6Joint.PilotBox.CubicBinding2346.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.CubicBinding2346

/-- Match all original cubic coefficients in projected output row 13. -/
theorem row13 : ∀ j, EntryMatches 13 j := by
  decide +kernel

end MUB6Joint.PilotBox.CubicBinding2346
