import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection05Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection05Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection05Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection05Block03

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem projection05 : ∀ a : Fin 16, projectionOK 5 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨projectionChecked05_00, projectionChecked05_01, projectionChecked05_02, projectionChecked05_03, projectionChecked05_04, projectionChecked05_05, projectionChecked05_06, projectionChecked05_07, projectionChecked05_08, projectionChecked05_09, projectionChecked05_10, projectionChecked05_11, projectionChecked05_12, projectionChecked05_13, projectionChecked05_14, projectionChecked05_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
