import MUB6Joint.PilotBox.Cap2346WeightedQuartic.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.Cap2346WeightedQuartic
open scoped BigOperators

/-- The exact mass of output row 0 and product column block 4. -/
theorem mass0_4 : blockMass 0 4 = masses 0 4 := by
  decide +kernel

/-- The exact mass of output row 0 and product column block 5. -/
theorem mass0_5 : blockMass 0 5 = masses 0 5 := by
  decide +kernel

/-- The exact mass of output row 0 and product column block 6. -/
theorem mass0_6 : blockMass 0 6 = masses 0 6 := by
  decide +kernel

/-- The exact mass of output row 0 and product column block 7. -/
theorem mass0_7 : blockMass 0 7 = masses 0 7 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346WeightedQuartic
