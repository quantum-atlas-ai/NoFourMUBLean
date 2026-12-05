import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel18Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel18Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel18Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel18Block03
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel18Block04
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel18Block05
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel18Block06
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel18Block07

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem channel18 : ∀ a : Fin 16, channelOK 18 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨channelChecked18_00, channelChecked18_01, channelChecked18_02, channelChecked18_03, channelChecked18_04, channelChecked18_05, channelChecked18_06, channelChecked18_07, channelChecked18_08, channelChecked18_09, channelChecked18_10, channelChecked18_11, channelChecked18_12, channelChecked18_13, channelChecked18_14, channelChecked18_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
