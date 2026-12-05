import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel07Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel07Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel07Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel07Block03
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel07Block04
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel07Block05
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel07Block06
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel07Block07

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem channel07 : ∀ a : Fin 16, channelOK 7 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨channelChecked07_00, channelChecked07_01, channelChecked07_02, channelChecked07_03, channelChecked07_04, channelChecked07_05, channelChecked07_06, channelChecked07_07, channelChecked07_08, channelChecked07_09, channelChecked07_10, channelChecked07_11, channelChecked07_12, channelChecked07_13, channelChecked07_14, channelChecked07_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
