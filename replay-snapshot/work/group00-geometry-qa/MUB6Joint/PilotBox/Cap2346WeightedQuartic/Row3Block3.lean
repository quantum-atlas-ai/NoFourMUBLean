import MUB6Joint.PilotBox.Cap2346WeightedQuartic.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.Cap2346WeightedQuartic
open scoped BigOperators

/-- The exact mass of output row 3 and product column block 12. -/
theorem mass3_12 : blockMass 3 12 = masses 3 12 := by
  decide +kernel

/-- The exact mass of output row 3 and product column block 13. -/
theorem mass3_13 : blockMass 3 13 = masses 3 13 := by
  decide +kernel

/-- The exact mass of output row 3 and product column block 14. -/
theorem mass3_14 : blockMass 3 14 = masses 3 14 := by
  decide +kernel

/-- The exact mass of output row 3 and product column block 15. -/
theorem mass3_15 : blockMass 3 15 = masses 3 15 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346WeightedQuartic
