import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel02Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel02Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel02Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel02Block03
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel02Block04
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel02Block05
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel02Block06
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel02Block07

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem channel02 : ∀ a : Fin 16, channelOK 2 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨channelChecked02_00, channelChecked02_01, channelChecked02_02, channelChecked02_03, channelChecked02_04, channelChecked02_05, channelChecked02_06, channelChecked02_07, channelChecked02_08, channelChecked02_09, channelChecked02_10, channelChecked02_11, channelChecked02_12, channelChecked02_13, channelChecked02_14, channelChecked02_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
