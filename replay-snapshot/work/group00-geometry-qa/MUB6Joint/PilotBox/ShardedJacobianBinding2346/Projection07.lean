import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection07Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection07Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection07Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection07Block03

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem projection07 : ∀ a : Fin 16, projectionOK 7 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨projectionChecked07_00, projectionChecked07_01, projectionChecked07_02, projectionChecked07_03, projectionChecked07_04, projectionChecked07_05, projectionChecked07_06, projectionChecked07_07, projectionChecked07_08, projectionChecked07_09, projectionChecked07_10, projectionChecked07_11, projectionChecked07_12, projectionChecked07_13, projectionChecked07_14, projectionChecked07_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
