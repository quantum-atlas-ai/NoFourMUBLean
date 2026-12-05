import MUB6Joint.PilotBox.Cap2346WeightedQuartic.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.Cap2346WeightedQuartic
open scoped BigOperators

/-- The exact mass of output row 1 and product column block 8. -/
theorem mass1_8 : blockMass 1 8 = masses 1 8 := by
  decide +kernel

/-- The exact mass of output row 1 and product column block 9. -/
theorem mass1_9 : blockMass 1 9 = masses 1 9 := by
  decide +kernel

/-- The exact mass of output row 1 and product column block 10. -/
theorem mass1_10 : blockMass 1 10 = masses 1 10 := by
  decide +kernel

/-- The exact mass of output row 1 and product column block 11. -/
theorem mass1_11 : blockMass 1 11 = masses 1 11 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346WeightedQuartic
