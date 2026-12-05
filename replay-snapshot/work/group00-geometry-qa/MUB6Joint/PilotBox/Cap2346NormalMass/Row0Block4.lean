import MUB6Joint.PilotBox.Cap2346NormalMass.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

/-- Exact mass of output row 0, product column block 12. -/
theorem mass0_12 : blockMass 0 12 = masses 0 12 := by
  decide +kernel

/-- Exact mass of output row 0, product column block 13. -/
theorem mass0_13 : blockMass 0 13 = masses 0 13 := by
  decide +kernel

/-- Exact mass of output row 0, product column block 14. -/
theorem mass0_14 : blockMass 0 14 = masses 0 14 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346NormalMass
