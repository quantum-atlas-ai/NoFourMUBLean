import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection03Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection03Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection03Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection03Block03

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem projection03 : ∀ a : Fin 16, projectionOK 3 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨projectionChecked03_00, projectionChecked03_01, projectionChecked03_02, projectionChecked03_03, projectionChecked03_04, projectionChecked03_05, projectionChecked03_06, projectionChecked03_07, projectionChecked03_08, projectionChecked03_09, projectionChecked03_10, projectionChecked03_11, projectionChecked03_12, projectionChecked03_13, projectionChecked03_14, projectionChecked03_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
