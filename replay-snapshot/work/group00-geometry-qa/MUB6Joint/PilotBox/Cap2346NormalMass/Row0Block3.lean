import MUB6Joint.PilotBox.Cap2346NormalMass.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

/-- Exact mass of output row 0, product column block 9. -/
theorem mass0_9 : blockMass 0 9 = masses 0 9 := by
  decide +kernel

/-- Exact mass of output row 0, product column block 10. -/
theorem mass0_10 : blockMass 0 10 = masses 0 10 := by
  decide +kernel

/-- Exact mass of output row 0, product column block 11. -/
theorem mass0_11 : blockMass 0 11 = masses 0 11 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346NormalMass
