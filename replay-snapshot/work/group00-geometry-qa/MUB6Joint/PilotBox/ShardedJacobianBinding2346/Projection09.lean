import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection09Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection09Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection09Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection09Block03

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem projection09 : ∀ a : Fin 16, projectionOK 9 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨projectionChecked09_00, projectionChecked09_01, projectionChecked09_02, projectionChecked09_03, projectionChecked09_04, projectionChecked09_05, projectionChecked09_06, projectionChecked09_07, projectionChecked09_08, projectionChecked09_09, projectionChecked09_10, projectionChecked09_11, projectionChecked09_12, projectionChecked09_13, projectionChecked09_14, projectionChecked09_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
