import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel12Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel12Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel12Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel12Block03
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel12Block04
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel12Block05
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel12Block06
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel12Block07

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem channel12 : ∀ a : Fin 16, channelOK 12 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨channelChecked12_00, channelChecked12_01, channelChecked12_02, channelChecked12_03, channelChecked12_04, channelChecked12_05, channelChecked12_06, channelChecked12_07, channelChecked12_08, channelChecked12_09, channelChecked12_10, channelChecked12_11, channelChecked12_12, channelChecked12_13, channelChecked12_14, channelChecked12_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
