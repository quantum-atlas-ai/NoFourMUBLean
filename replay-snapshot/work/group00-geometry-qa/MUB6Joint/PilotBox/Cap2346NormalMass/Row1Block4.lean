import MUB6Joint.PilotBox.Cap2346NormalMass.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

/-- Exact mass of output row 1, product column block 12. -/
theorem mass1_12 : blockMass 1 12 = masses 1 12 := by
  decide +kernel

/-- Exact mass of output row 1, product column block 13. -/
theorem mass1_13 : blockMass 1 13 = masses 1 13 := by
  decide +kernel

/-- Exact mass of output row 1, product column block 14. -/
theorem mass1_14 : blockMass 1 14 = masses 1 14 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346NormalMass
