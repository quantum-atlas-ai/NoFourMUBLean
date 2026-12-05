import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel08Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel08Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel08Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel08Block03
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel08Block04
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel08Block05
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel08Block06
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel08Block07

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem channel08 : ∀ a : Fin 16, channelOK 8 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨channelChecked08_00, channelChecked08_01, channelChecked08_02, channelChecked08_03, channelChecked08_04, channelChecked08_05, channelChecked08_06, channelChecked08_07, channelChecked08_08, channelChecked08_09, channelChecked08_10, channelChecked08_11, channelChecked08_12, channelChecked08_13, channelChecked08_14, channelChecked08_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
