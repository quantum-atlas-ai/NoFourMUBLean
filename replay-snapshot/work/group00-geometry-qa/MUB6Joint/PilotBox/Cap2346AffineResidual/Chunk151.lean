import MUB6Joint.PilotBox.Cap2346AffineResidual.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 70096. -/
def box151 : Box := ![⟨1073741824, 2147483648⟩, ⟨2147483648, 3221225472⟩, ⟨-2147483648, -1073741824⟩, ⟨3221225472, 4294967296⟩]

/-- Exact branch instructions at subdivision node 70096. -/
def tree151 : Tree :=
  .branch 0 (.branch 1 (.branch 2 (.leaf 0) (.branch 3 (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf 2) (.leaf 0)) (.branch 3 (.branch 0 (.leaf 2) (.leaf 2)) (.leaf 0))) (.leaf 0)) (.branch 1 (.branch 2 (.leaf 0) (.branch 3 (.branch 0 (.branch 1 (.leaf 2) (.leaf 0)) (.branch 1 (.leaf 2) (.leaf 0))) (.leaf 0))) (.leaf 0))) (.leaf 0))) (.leaf 0)) (.leaf 0)

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check151 : check capTest box151 tree151 = true := by
  decide +kernel

#print axioms check151

end MUB6Joint.PilotBox.Cap2346AffineResidual
