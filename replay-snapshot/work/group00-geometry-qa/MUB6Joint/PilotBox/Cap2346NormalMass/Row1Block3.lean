import MUB6Joint.PilotBox.Cap2346NormalMass.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

/-- Exact mass of output row 1, product column block 9. -/
theorem mass1_9 : blockMass 1 9 = masses 1 9 := by
  decide +kernel

/-- Exact mass of output row 1, product column block 10. -/
theorem mass1_10 : blockMass 1 10 = masses 1 10 := by
  decide +kernel

/-- Exact mass of output row 1, product column block 11. -/
theorem mass1_11 : blockMass 1 11 = masses 1 11 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346NormalMass
