import MUB6Joint.PilotBox.Cap2346WeightedQuartic.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.Cap2346WeightedQuartic
open scoped BigOperators

/-- The exact mass of output row 0 and product column block 8. -/
theorem mass0_8 : blockMass 0 8 = masses 0 8 := by
  decide +kernel

/-- The exact mass of output row 0 and product column block 9. -/
theorem mass0_9 : blockMass 0 9 = masses 0 9 := by
  decide +kernel

/-- The exact mass of output row 0 and product column block 10. -/
theorem mass0_10 : blockMass 0 10 = masses 0 10 := by
  decide +kernel

/-- The exact mass of output row 0 and product column block 11. -/
theorem mass0_11 : blockMass 0 11 = masses 0 11 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346WeightedQuartic
