import MUB6Joint.PilotBox.Cap2346NormalMass.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

/-- Exact mass of output row 1, product column block 15. -/
theorem mass1_15 : blockMass 1 15 = masses 1 15 := by
  decide +kernel

/-- Exact mass of output row 1, product column block 16. -/
theorem mass1_16 : blockMass 1 16 = masses 1 16 := by
  decide +kernel

/-- Exact mass of output row 1, product column block 17. -/
theorem mass1_17 : blockMass 1 17 = masses 1 17 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346NormalMass
