import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection06Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection06Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection06Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection06Block03

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem projection06 : ∀ a : Fin 16, projectionOK 6 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨projectionChecked06_00, projectionChecked06_01, projectionChecked06_02, projectionChecked06_03, projectionChecked06_04, projectionChecked06_05, projectionChecked06_06, projectionChecked06_07, projectionChecked06_08, projectionChecked06_09, projectionChecked06_10, projectionChecked06_11, projectionChecked06_12, projectionChecked06_13, projectionChecked06_14, projectionChecked06_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
