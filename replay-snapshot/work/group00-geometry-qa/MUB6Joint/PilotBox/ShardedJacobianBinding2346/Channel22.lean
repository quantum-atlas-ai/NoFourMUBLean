import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel22Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel22Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel22Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel22Block03
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel22Block04
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel22Block05
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel22Block06
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel22Block07

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem channel22 : ∀ a : Fin 16, channelOK 22 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨channelChecked22_00, channelChecked22_01, channelChecked22_02, channelChecked22_03, channelChecked22_04, channelChecked22_05, channelChecked22_06, channelChecked22_07, channelChecked22_08, channelChecked22_09, channelChecked22_10, channelChecked22_11, channelChecked22_12, channelChecked22_13, channelChecked22_14, channelChecked22_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
