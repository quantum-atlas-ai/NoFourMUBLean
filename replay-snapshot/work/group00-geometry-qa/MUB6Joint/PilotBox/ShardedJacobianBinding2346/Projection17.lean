import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection17Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection17Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection17Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection17Block03

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem projection17 : ∀ a : Fin 16, projectionOK 17 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨projectionChecked17_00, projectionChecked17_01, projectionChecked17_02, projectionChecked17_03, projectionChecked17_04, projectionChecked17_05, projectionChecked17_06, projectionChecked17_07, projectionChecked17_08, projectionChecked17_09, projectionChecked17_10, projectionChecked17_11, projectionChecked17_12, projectionChecked17_13, projectionChecked17_14, projectionChecked17_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
