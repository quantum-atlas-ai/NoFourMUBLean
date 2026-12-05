import MUB6Joint.PilotBox.Cap2346CubicCap.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 50000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.Cap2346CubicCap
open CapBoxRange CapBoxTree

/-- The exact subdivision below published direction-box node 4. -/
def tree00 : Tree := .branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.leaf 0) (.branch 1 (.leaf 0) (.branch 2 (.leaf 0) (.leaf 1))))) (.leaf 1)) (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.leaf 1)) (.branch 2 (.leaf 0) (.leaf 1))) (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.leaf 0) (.leaf 1)) (.branch 2 (.leaf 0) (.leaf 1))))) (.leaf 1)) (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 2))) (.leaf 1))))) (.leaf 1))) (.branch 1 (.leaf 1) (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.leaf 1) (.branch 2 (.branch 3 (.leaf 1) (.leaf 2)) (.leaf 1))) (.leaf 1))) (.leaf 1)))

/-- All terminal tests in this closed box succeed in exact arithmetic. -/
theorem pass00 : check cubicTest (![⟨-4294967296,0⟩, ⟨-4294967296,0⟩, ⟨-4294967296,0⟩, ⟨-4294967296,0⟩] : Box) tree00 = true := by
  decide +kernel

#print axioms pass00

end MUB6Joint.PilotBox.Cap2346CubicCap
