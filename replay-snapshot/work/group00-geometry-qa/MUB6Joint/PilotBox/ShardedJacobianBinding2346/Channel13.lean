import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel13Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel13Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel13Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel13Block03
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel13Block04
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel13Block05
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel13Block06
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel13Block07

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem channel13 : ∀ a : Fin 16, channelOK 13 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨channelChecked13_00, channelChecked13_01, channelChecked13_02, channelChecked13_03, channelChecked13_04, channelChecked13_05, channelChecked13_06, channelChecked13_07, channelChecked13_08, channelChecked13_09, channelChecked13_10, channelChecked13_11, channelChecked13_12, channelChecked13_13, channelChecked13_14, channelChecked13_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
