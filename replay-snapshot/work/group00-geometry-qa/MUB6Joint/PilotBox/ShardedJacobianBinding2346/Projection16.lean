import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection16Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection16Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection16Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection16Block03

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem projection16 : ∀ a : Fin 16, projectionOK 16 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨projectionChecked16_00, projectionChecked16_01, projectionChecked16_02, projectionChecked16_03, projectionChecked16_04, projectionChecked16_05, projectionChecked16_06, projectionChecked16_07, projectionChecked16_08, projectionChecked16_09, projectionChecked16_10, projectionChecked16_11, projectionChecked16_12, projectionChecked16_13, projectionChecked16_14, projectionChecked16_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
