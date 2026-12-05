import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection11Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection11Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection11Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection11Block03

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem projection11 : ∀ a : Fin 16, projectionOK 11 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨projectionChecked11_00, projectionChecked11_01, projectionChecked11_02, projectionChecked11_03, projectionChecked11_04, projectionChecked11_05, projectionChecked11_06, projectionChecked11_07, projectionChecked11_08, projectionChecked11_09, projectionChecked11_10, projectionChecked11_11, projectionChecked11_12, projectionChecked11_13, projectionChecked11_14, projectionChecked11_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
