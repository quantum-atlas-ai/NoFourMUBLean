import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel03Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel03Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel03Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel03Block03
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel03Block04
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel03Block05
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel03Block06
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel03Block07

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem channel03 : ∀ a : Fin 16, channelOK 3 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨channelChecked03_00, channelChecked03_01, channelChecked03_02, channelChecked03_03, channelChecked03_04, channelChecked03_05, channelChecked03_06, channelChecked03_07, channelChecked03_08, channelChecked03_09, channelChecked03_10, channelChecked03_11, channelChecked03_12, channelChecked03_13, channelChecked03_14, channelChecked03_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
