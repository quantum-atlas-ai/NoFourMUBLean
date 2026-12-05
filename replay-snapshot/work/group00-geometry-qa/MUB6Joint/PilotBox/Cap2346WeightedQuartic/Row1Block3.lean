import MUB6Joint.PilotBox.Cap2346WeightedQuartic.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.Cap2346WeightedQuartic
open scoped BigOperators

/-- The exact mass of output row 1 and product column block 12. -/
theorem mass1_12 : blockMass 1 12 = masses 1 12 := by
  decide +kernel

/-- The exact mass of output row 1 and product column block 13. -/
theorem mass1_13 : blockMass 1 13 = masses 1 13 := by
  decide +kernel

/-- The exact mass of output row 1 and product column block 14. -/
theorem mass1_14 : blockMass 1 14 = masses 1 14 := by
  decide +kernel

/-- The exact mass of output row 1 and product column block 15. -/
theorem mass1_15 : blockMass 1 15 = masses 1 15 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346WeightedQuartic
