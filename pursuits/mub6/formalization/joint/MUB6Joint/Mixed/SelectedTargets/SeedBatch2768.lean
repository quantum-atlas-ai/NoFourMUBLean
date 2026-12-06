import MUB6Joint.Mixed.SelectedTargets.Core

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.SeedAtlas.Mixed.Selected
def seedBatch2768 (_ : Nat) : List CapTag := []
theorem seedBatch2768_closed (j : Nat) : RowClosed (seedBatch2768 j) := by rfl

end NoFourMUBs.SeedAtlas.Mixed.Selected
