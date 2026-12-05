import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection18Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection18Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection18Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection18Block03

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem projection18 : ∀ a : Fin 16, projectionOK 18 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨projectionChecked18_00, projectionChecked18_01, projectionChecked18_02, projectionChecked18_03, projectionChecked18_04, projectionChecked18_05, projectionChecked18_06, projectionChecked18_07, projectionChecked18_08, projectionChecked18_09, projectionChecked18_10, projectionChecked18_11, projectionChecked18_12, projectionChecked18_13, projectionChecked18_14, projectionChecked18_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
