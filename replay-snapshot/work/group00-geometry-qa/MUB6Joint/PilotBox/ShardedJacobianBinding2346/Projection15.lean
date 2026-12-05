import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection15Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection15Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection15Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection15Block03

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem projection15 : ∀ a : Fin 16, projectionOK 15 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨projectionChecked15_00, projectionChecked15_01, projectionChecked15_02, projectionChecked15_03, projectionChecked15_04, projectionChecked15_05, projectionChecked15_06, projectionChecked15_07, projectionChecked15_08, projectionChecked15_09, projectionChecked15_10, projectionChecked15_11, projectionChecked15_12, projectionChecked15_13, projectionChecked15_14, projectionChecked15_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
