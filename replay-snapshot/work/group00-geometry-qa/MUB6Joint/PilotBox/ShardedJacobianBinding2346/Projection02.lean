import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection02Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection02Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection02Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection02Block03

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem projection02 : ∀ a : Fin 16, projectionOK 2 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨projectionChecked02_00, projectionChecked02_01, projectionChecked02_02, projectionChecked02_03, projectionChecked02_04, projectionChecked02_05, projectionChecked02_06, projectionChecked02_07, projectionChecked02_08, projectionChecked02_09, projectionChecked02_10, projectionChecked02_11, projectionChecked02_12, projectionChecked02_13, projectionChecked02_14, projectionChecked02_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
