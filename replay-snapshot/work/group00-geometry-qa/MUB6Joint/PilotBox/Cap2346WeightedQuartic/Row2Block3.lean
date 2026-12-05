import MUB6Joint.PilotBox.Cap2346WeightedQuartic.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.Cap2346WeightedQuartic
open scoped BigOperators

/-- The exact mass of output row 2 and product column block 12. -/
theorem mass2_12 : blockMass 2 12 = masses 2 12 := by
  decide +kernel

/-- The exact mass of output row 2 and product column block 13. -/
theorem mass2_13 : blockMass 2 13 = masses 2 13 := by
  decide +kernel

/-- The exact mass of output row 2 and product column block 14. -/
theorem mass2_14 : blockMass 2 14 = masses 2 14 := by
  decide +kernel

/-- The exact mass of output row 2 and product column block 15. -/
theorem mass2_15 : blockMass 2 15 = masses 2 15 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346WeightedQuartic
