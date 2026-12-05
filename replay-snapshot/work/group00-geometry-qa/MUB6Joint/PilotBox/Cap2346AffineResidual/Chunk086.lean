import MUB6Joint.PilotBox.Cap2346AffineResidual.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 40387. -/
def box086 : Box := ![⟨-4294967296, -3221225472⟩, ⟨0, 2147483648⟩, ⟨0, 2147483648⟩, ⟨2147483648, 4294967296⟩]

/-- Exact branch instructions at subdivision node 40387. -/
def tree086 : Tree :=
  .branch 1 (.branch 2 (.branch 3 (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.branch 3 (.branch 0 (.branch 1 (.branch 2 (.leaf 2) (.leaf 2)) (.branch 2 (.leaf 2) (.branch 3 (.leaf 1) (.branch 0 (.leaf 0) (.leaf 2))))) (.branch 1 (.leaf 2) (.branch 2 (.leaf 2) (.leaf 1)))) (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.leaf 2) (.branch 3 (.leaf 2) (.leaf 0))) (.branch 2 (.branch 3 (.leaf 2) (.leaf 0)) (.branch 3 (.branch 0 (.leaf 0) (.leaf 2)) (.leaf 0)))))) (.branch 3 (.leaf 1) (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.branch 3 (.branch 0 (.leaf 0) (.branch 1 (.leaf 2) (.branch 2 (.leaf 2) (.leaf 1)))) (.leaf 0)) (.branch 3 (.leaf 1) (.leaf 0))) (.branch 2 (.branch 3 (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.leaf 2) (.leaf 1)) (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 1)))) (.leaf 0)) (.branch 3 (.leaf 1) (.leaf 0))))))) (.branch 2 (.branch 3 (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf 2) (.branch 0 (.leaf 0) (.leaf 2))) (.branch 3 (.leaf 1) (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.leaf 2) (.leaf 0)) (.leaf 0))))) (.branch 2 (.branch 3 (.branch 0 (.leaf 2) (.leaf 2)) (.leaf 0)) (.branch 3 (.leaf 1) (.leaf 0)))) (.branch 1 (.branch 2 (.leaf 2) (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.leaf 2) (.branch 2 (.leaf 2) (.leaf 1))) (.leaf 1)))) (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.leaf 2) (.leaf 2))) (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.leaf 2) (.leaf 1)) (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 1))) (.branch 1 (.leaf 2) (.branch 2 (.leaf 2) (.leaf 1)))))))) (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.branch 3 (.branch 0 (.leaf 0) (.leaf 2)) (.leaf 0)) (.branch 3 (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.leaf 2) (.leaf 2)) (.branch 2 (.leaf 2) (.branch 3 (.leaf 2) (.leaf 0))))) (.leaf 0))) (.branch 2 (.branch 3 (.branch 0 (.leaf 0) (.branch 1 (.leaf 2) (.leaf 0))) (.leaf 0)) (.branch 3 (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.branch 3 (.leaf 2) (.leaf 0)) (.branch 3 (.branch 0 (.leaf 0) (.leaf 2)) (.leaf 0))) (.leaf 0))) (.leaf 0)))))) (.branch 3 (.leaf 1) (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.branch 3 (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 1)) (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0)) (.leaf 0))))))) (.leaf 0)) (.branch 3 (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 1)) (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 1)))) (.leaf 0))) (.branch 2 (.branch 3 (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.branch 3 (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.branch 0 (.leaf 0) (.branch 1 (.leaf 2) (.branch 2 (.leaf 2) (.leaf 1)))) (.leaf 0)) (.branch 3 (.leaf 1) (.leaf 0))) (.leaf 0)) (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.leaf 2) (.leaf 2)) (.leaf 0)) (.branch 1 (.leaf 2) (.leaf 2)))) (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 1)) (.leaf 0)) (.branch 1 (.branch 2 (.leaf 2) (.leaf 1)) (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.leaf 0) (.leaf 2))) (.leaf 1)))))) (.branch 2 (.branch 3 (.branch 0 (.branch 1 (.branch 2 (.leaf 2) (.leaf 1)) (.branch 2 (.leaf 2) (.leaf 1))) (.leaf 1)) (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.leaf 2) (.branch 3 (.leaf 2) (.leaf 0))) (.branch 2 (.branch 3 (.leaf 2) (.leaf 0)) (.branch 3 (.branch 0 (.leaf 0) (.leaf 2)) (.leaf 0)))))) (.branch 3 (.leaf 1) (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 1)) (.leaf 0))))))) (.leaf 0)) (.branch 3 (.leaf 1) (.leaf 0))) (.branch 2 (.branch 3 (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.branch 3 (.branch 0 (.leaf 0) (.branch 1 (.leaf 1) (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 1)))) (.leaf 0)) (.branch 3 (.leaf 1) (.leaf 0))) (.leaf 0))) (.leaf 0)) (.branch 3 (.branch 0 (.leaf 0) (.leaf 1)) (.leaf 0))))) (.leaf 0)) (.branch 3 (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)))

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check086 : check capTest box086 tree086 = true := by
  decide +kernel

#print axioms check086

end MUB6Joint.PilotBox.Cap2346AffineResidual
