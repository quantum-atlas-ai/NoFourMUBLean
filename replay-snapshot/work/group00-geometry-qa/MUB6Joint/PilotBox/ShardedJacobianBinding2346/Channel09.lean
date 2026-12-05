import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel09Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel09Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel09Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel09Block03
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel09Block04
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel09Block05
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel09Block06
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel09Block07

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem channel09 : ∀ a : Fin 16, channelOK 9 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨channelChecked09_00, channelChecked09_01, channelChecked09_02, channelChecked09_03, channelChecked09_04, channelChecked09_05, channelChecked09_06, channelChecked09_07, channelChecked09_08, channelChecked09_09, channelChecked09_10, channelChecked09_11, channelChecked09_12, channelChecked09_13, channelChecked09_14, channelChecked09_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
