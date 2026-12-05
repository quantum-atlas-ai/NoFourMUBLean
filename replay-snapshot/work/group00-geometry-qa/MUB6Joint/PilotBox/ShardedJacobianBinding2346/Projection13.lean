import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection13Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection13Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection13Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection13Block03

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem projection13 : ∀ a : Fin 16, projectionOK 13 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨projectionChecked13_00, projectionChecked13_01, projectionChecked13_02, projectionChecked13_03, projectionChecked13_04, projectionChecked13_05, projectionChecked13_06, projectionChecked13_07, projectionChecked13_08, projectionChecked13_09, projectionChecked13_10, projectionChecked13_11, projectionChecked13_12, projectionChecked13_13, projectionChecked13_14, projectionChecked13_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
