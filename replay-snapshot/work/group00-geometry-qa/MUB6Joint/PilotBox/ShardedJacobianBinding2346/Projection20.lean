import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection20Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection20Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection20Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection20Block03

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem projection20 : ∀ a : Fin 16, projectionOK 20 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨projectionChecked20_00, projectionChecked20_01, projectionChecked20_02, projectionChecked20_03, projectionChecked20_04, projectionChecked20_05, projectionChecked20_06, projectionChecked20_07, projectionChecked20_08, projectionChecked20_09, projectionChecked20_10, projectionChecked20_11, projectionChecked20_12, projectionChecked20_13, projectionChecked20_14, projectionChecked20_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
