import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection19Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection19Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection19Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection19Block03

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem projection19 : ∀ a : Fin 16, projectionOK 19 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨projectionChecked19_00, projectionChecked19_01, projectionChecked19_02, projectionChecked19_03, projectionChecked19_04, projectionChecked19_05, projectionChecked19_06, projectionChecked19_07, projectionChecked19_08, projectionChecked19_09, projectionChecked19_10, projectionChecked19_11, projectionChecked19_12, projectionChecked19_13, projectionChecked19_14, projectionChecked19_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
