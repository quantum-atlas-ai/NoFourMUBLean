import MUB6Joint.PilotBox.Cap2346NormalMass.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

/-- Exact mass of output row 1, product column block 0. -/
theorem mass1_0 : blockMass 1 0 = masses 1 0 := by
  decide +kernel

/-- Exact mass of output row 1, product column block 1. -/
theorem mass1_1 : blockMass 1 1 = masses 1 1 := by
  decide +kernel

/-- Exact mass of output row 1, product column block 2. -/
theorem mass1_2 : blockMass 1 2 = masses 1 2 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346NormalMass
