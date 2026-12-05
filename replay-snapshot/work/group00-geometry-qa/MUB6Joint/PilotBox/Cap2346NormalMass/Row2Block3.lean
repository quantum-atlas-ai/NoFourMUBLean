import MUB6Joint.PilotBox.Cap2346NormalMass.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

/-- Exact mass of output row 2, product column block 9. -/
theorem mass2_9 : blockMass 2 9 = masses 2 9 := by
  decide +kernel

/-- Exact mass of output row 2, product column block 10. -/
theorem mass2_10 : blockMass 2 10 = masses 2 10 := by
  decide +kernel

/-- Exact mass of output row 2, product column block 11. -/
theorem mass2_11 : blockMass 2 11 = masses 2 11 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346NormalMass
