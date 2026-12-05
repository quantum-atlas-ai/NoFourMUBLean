import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection12Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection12Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection12Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection12Block03

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem projection12 : ∀ a : Fin 16, projectionOK 12 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨projectionChecked12_00, projectionChecked12_01, projectionChecked12_02, projectionChecked12_03, projectionChecked12_04, projectionChecked12_05, projectionChecked12_06, projectionChecked12_07, projectionChecked12_08, projectionChecked12_09, projectionChecked12_10, projectionChecked12_11, projectionChecked12_12, projectionChecked12_13, projectionChecked12_14, projectionChecked12_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
