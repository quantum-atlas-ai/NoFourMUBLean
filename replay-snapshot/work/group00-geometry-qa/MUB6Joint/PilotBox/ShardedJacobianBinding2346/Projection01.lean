import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection01Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection01Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection01Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection01Block03

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem projection01 : ∀ a : Fin 16, projectionOK 1 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨projectionChecked01_00, projectionChecked01_01, projectionChecked01_02, projectionChecked01_03, projectionChecked01_04, projectionChecked01_05, projectionChecked01_06, projectionChecked01_07, projectionChecked01_08, projectionChecked01_09, projectionChecked01_10, projectionChecked01_11, projectionChecked01_12, projectionChecked01_13, projectionChecked01_14, projectionChecked01_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
