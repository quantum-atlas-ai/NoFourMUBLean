import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel16Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel16Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel16Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel16Block03
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel16Block04
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel16Block05
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel16Block06
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel16Block07

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem channel16 : ∀ a : Fin 16, channelOK 16 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨channelChecked16_00, channelChecked16_01, channelChecked16_02, channelChecked16_03, channelChecked16_04, channelChecked16_05, channelChecked16_06, channelChecked16_07, channelChecked16_08, channelChecked16_09, channelChecked16_10, channelChecked16_11, channelChecked16_12, channelChecked16_13, channelChecked16_14, channelChecked16_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
