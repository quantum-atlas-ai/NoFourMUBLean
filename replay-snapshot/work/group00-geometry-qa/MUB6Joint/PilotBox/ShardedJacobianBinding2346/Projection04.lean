import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection04Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection04Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection04Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection04Block03

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem projection04 : ∀ a : Fin 16, projectionOK 4 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨projectionChecked04_00, projectionChecked04_01, projectionChecked04_02, projectionChecked04_03, projectionChecked04_04, projectionChecked04_05, projectionChecked04_06, projectionChecked04_07, projectionChecked04_08, projectionChecked04_09, projectionChecked04_10, projectionChecked04_11, projectionChecked04_12, projectionChecked04_13, projectionChecked04_14, projectionChecked04_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
