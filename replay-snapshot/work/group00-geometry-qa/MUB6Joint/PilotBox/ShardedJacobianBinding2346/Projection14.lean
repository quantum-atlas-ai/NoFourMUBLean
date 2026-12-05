import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection14Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection14Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection14Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection14Block03

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem projection14 : ∀ a : Fin 16, projectionOK 14 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨projectionChecked14_00, projectionChecked14_01, projectionChecked14_02, projectionChecked14_03, projectionChecked14_04, projectionChecked14_05, projectionChecked14_06, projectionChecked14_07, projectionChecked14_08, projectionChecked14_09, projectionChecked14_10, projectionChecked14_11, projectionChecked14_12, projectionChecked14_13, projectionChecked14_14, projectionChecked14_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
