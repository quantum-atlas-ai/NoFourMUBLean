import MUB6Joint.PilotBox.Cap2346WeightedQuartic.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.Cap2346WeightedQuartic
open scoped BigOperators

/-- The exact mass of output row 2 and product column block 8. -/
theorem mass2_8 : blockMass 2 8 = masses 2 8 := by
  decide +kernel

/-- The exact mass of output row 2 and product column block 9. -/
theorem mass2_9 : blockMass 2 9 = masses 2 9 := by
  decide +kernel

/-- The exact mass of output row 2 and product column block 10. -/
theorem mass2_10 : blockMass 2 10 = masses 2 10 := by
  decide +kernel

/-- The exact mass of output row 2 and product column block 11. -/
theorem mass2_11 : blockMass 2 11 = masses 2 11 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346WeightedQuartic
