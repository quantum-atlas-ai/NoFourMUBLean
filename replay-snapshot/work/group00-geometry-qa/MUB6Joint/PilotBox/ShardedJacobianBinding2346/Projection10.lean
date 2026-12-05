import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection10Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection10Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection10Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection10Block03

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem projection10 : ∀ a : Fin 16, projectionOK 10 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨projectionChecked10_00, projectionChecked10_01, projectionChecked10_02, projectionChecked10_03, projectionChecked10_04, projectionChecked10_05, projectionChecked10_06, projectionChecked10_07, projectionChecked10_08, projectionChecked10_09, projectionChecked10_10, projectionChecked10_11, projectionChecked10_12, projectionChecked10_13, projectionChecked10_14, projectionChecked10_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
