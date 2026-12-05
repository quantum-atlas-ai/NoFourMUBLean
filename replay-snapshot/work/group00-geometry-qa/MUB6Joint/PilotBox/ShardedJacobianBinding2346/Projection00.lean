import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection00Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection00Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection00Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection00Block03

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem projection00 : ∀ a : Fin 16, projectionOK 0 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨projectionChecked00_00, projectionChecked00_01, projectionChecked00_02, projectionChecked00_03, projectionChecked00_04, projectionChecked00_05, projectionChecked00_06, projectionChecked00_07, projectionChecked00_08, projectionChecked00_09, projectionChecked00_10, projectionChecked00_11, projectionChecked00_12, projectionChecked00_13, projectionChecked00_14, projectionChecked00_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
