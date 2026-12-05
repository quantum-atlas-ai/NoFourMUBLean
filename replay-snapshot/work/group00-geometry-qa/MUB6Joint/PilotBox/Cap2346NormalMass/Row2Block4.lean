import MUB6Joint.PilotBox.Cap2346NormalMass.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

/-- Exact mass of output row 2, product column block 12. -/
theorem mass2_12 : blockMass 2 12 = masses 2 12 := by
  decide +kernel

/-- Exact mass of output row 2, product column block 13. -/
theorem mass2_13 : blockMass 2 13 = masses 2 13 := by
  decide +kernel

/-- Exact mass of output row 2, product column block 14. -/
theorem mass2_14 : blockMass 2 14 = masses 2 14 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346NormalMass
