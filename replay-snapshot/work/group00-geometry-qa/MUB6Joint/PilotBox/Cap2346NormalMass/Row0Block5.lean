import MUB6Joint.PilotBox.Cap2346NormalMass.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

/-- Exact mass of output row 0, product column block 15. -/
theorem mass0_15 : blockMass 0 15 = masses 0 15 := by
  decide +kernel

/-- Exact mass of output row 0, product column block 16. -/
theorem mass0_16 : blockMass 0 16 = masses 0 16 := by
  decide +kernel

/-- Exact mass of output row 0, product column block 17. -/
theorem mass0_17 : blockMass 0 17 = masses 0 17 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346NormalMass
