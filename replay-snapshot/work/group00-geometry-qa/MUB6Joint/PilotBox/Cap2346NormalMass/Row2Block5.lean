import MUB6Joint.PilotBox.Cap2346NormalMass.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

/-- Exact mass of output row 2, product column block 15. -/
theorem mass2_15 : blockMass 2 15 = masses 2 15 := by
  decide +kernel

/-- Exact mass of output row 2, product column block 16. -/
theorem mass2_16 : blockMass 2 16 = masses 2 16 := by
  decide +kernel

/-- Exact mass of output row 2, product column block 17. -/
theorem mass2_17 : blockMass 2 17 = masses 2 17 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346NormalMass
