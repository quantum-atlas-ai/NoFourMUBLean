import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel19Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel19Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel19Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel19Block03
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel19Block04
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel19Block05
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel19Block06
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel19Block07

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem channel19 : ∀ a : Fin 16, channelOK 19 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨channelChecked19_00, channelChecked19_01, channelChecked19_02, channelChecked19_03, channelChecked19_04, channelChecked19_05, channelChecked19_06, channelChecked19_07, channelChecked19_08, channelChecked19_09, channelChecked19_10, channelChecked19_11, channelChecked19_12, channelChecked19_13, channelChecked19_14, channelChecked19_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
