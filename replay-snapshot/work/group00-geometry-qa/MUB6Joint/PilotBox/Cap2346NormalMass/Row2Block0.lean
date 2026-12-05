import MUB6Joint.PilotBox.Cap2346NormalMass.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

/-- Exact mass of output row 2, product column block 0. -/
theorem mass2_0 : blockMass 2 0 = masses 2 0 := by
  decide +kernel

/-- Exact mass of output row 2, product column block 1. -/
theorem mass2_1 : blockMass 2 1 = masses 2 1 := by
  decide +kernel

/-- Exact mass of output row 2, product column block 2. -/
theorem mass2_2 : blockMass 2 2 = masses 2 2 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346NormalMass
