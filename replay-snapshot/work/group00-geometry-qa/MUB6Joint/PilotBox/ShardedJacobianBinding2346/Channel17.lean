import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel17Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel17Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel17Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel17Block03
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel17Block04
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel17Block05
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel17Block06
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel17Block07

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem channel17 : ∀ a : Fin 16, channelOK 17 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨channelChecked17_00, channelChecked17_01, channelChecked17_02, channelChecked17_03, channelChecked17_04, channelChecked17_05, channelChecked17_06, channelChecked17_07, channelChecked17_08, channelChecked17_09, channelChecked17_10, channelChecked17_11, channelChecked17_12, channelChecked17_13, channelChecked17_14, channelChecked17_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
