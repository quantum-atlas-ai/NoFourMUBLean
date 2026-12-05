import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel06Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel06Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel06Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel06Block03
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel06Block04
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel06Block05
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel06Block06
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel06Block07

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem channel06 : ∀ a : Fin 16, channelOK 6 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨channelChecked06_00, channelChecked06_01, channelChecked06_02, channelChecked06_03, channelChecked06_04, channelChecked06_05, channelChecked06_06, channelChecked06_07, channelChecked06_08, channelChecked06_09, channelChecked06_10, channelChecked06_11, channelChecked06_12, channelChecked06_13, channelChecked06_14, channelChecked06_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
