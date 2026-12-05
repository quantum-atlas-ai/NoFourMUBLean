import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection08Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection08Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection08Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection08Block03

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem projection08 : ∀ a : Fin 16, projectionOK 8 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨projectionChecked08_00, projectionChecked08_01, projectionChecked08_02, projectionChecked08_03, projectionChecked08_04, projectionChecked08_05, projectionChecked08_06, projectionChecked08_07, projectionChecked08_08, projectionChecked08_09, projectionChecked08_10, projectionChecked08_11, projectionChecked08_12, projectionChecked08_13, projectionChecked08_14, projectionChecked08_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
