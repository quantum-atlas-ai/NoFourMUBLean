import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel24Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel24Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel24Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel24Block03
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel24Block04
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel24Block05
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel24Block06
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel24Block07

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem channel24 : ∀ a : Fin 16, channelOK 24 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨channelChecked24_00, channelChecked24_01, channelChecked24_02, channelChecked24_03, channelChecked24_04, channelChecked24_05, channelChecked24_06, channelChecked24_07, channelChecked24_08, channelChecked24_09, channelChecked24_10, channelChecked24_11, channelChecked24_12, channelChecked24_13, channelChecked24_14, channelChecked24_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
