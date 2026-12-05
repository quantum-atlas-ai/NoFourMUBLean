import MUB6Joint.PilotBox.Cap2346AffineResidual.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 20291. -/
def box042 : Box := ![⟨-1073741824, 0⟩, ⟨-3221225472, -2147483648⟩, ⟨-2147483648, -1073741824⟩, ⟨3221225472, 4294967296⟩]

/-- Exact branch instructions at subdivision node 20291. -/
def tree042 : Tree :=
  .branch 0 (.branch 1 (.leaf 0) (.branch 2 (.branch 3 (.branch 0 (.branch 1 (.leaf 0) (.leaf 2)) (.leaf 2)) (.leaf 0)) (.branch 3 (.leaf 2) (.leaf 0)))) (.branch 1 (.leaf 0) (.branch 2 (.branch 3 (.branch 0 (.leaf 2) (.leaf 2)) (.leaf 0)) (.branch 3 (.leaf 2) (.leaf 0))))

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check042 : check capTest box042 tree042 = true := by
  decide +kernel

#print axioms check042

end MUB6Joint.PilotBox.Cap2346AffineResidual
