import MUB6Joint.PilotBox.Cap2346WeightedQuartic.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.Cap2346WeightedQuartic
open scoped BigOperators

/-- The exact mass of output row 1 and product column block 4. -/
theorem mass1_4 : blockMass 1 4 = masses 1 4 := by
  decide +kernel

/-- The exact mass of output row 1 and product column block 5. -/
theorem mass1_5 : blockMass 1 5 = masses 1 5 := by
  decide +kernel

/-- The exact mass of output row 1 and product column block 6. -/
theorem mass1_6 : blockMass 1 6 = masses 1 6 := by
  decide +kernel

/-- The exact mass of output row 1 and product column block 7. -/
theorem mass1_7 : blockMass 1 7 = masses 1 7 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346WeightedQuartic
