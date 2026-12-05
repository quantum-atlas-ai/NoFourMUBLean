import MUB6Joint.PilotBox.Cap2346WeightedQuartic.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.Cap2346WeightedQuartic
open scoped BigOperators

/-- The exact mass of output row 2 and product column block 4. -/
theorem mass2_4 : blockMass 2 4 = masses 2 4 := by
  decide +kernel

/-- The exact mass of output row 2 and product column block 5. -/
theorem mass2_5 : blockMass 2 5 = masses 2 5 := by
  decide +kernel

/-- The exact mass of output row 2 and product column block 6. -/
theorem mass2_6 : blockMass 2 6 = masses 2 6 := by
  decide +kernel

/-- The exact mass of output row 2 and product column block 7. -/
theorem mass2_7 : blockMass 2 7 = masses 2 7 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346WeightedQuartic
