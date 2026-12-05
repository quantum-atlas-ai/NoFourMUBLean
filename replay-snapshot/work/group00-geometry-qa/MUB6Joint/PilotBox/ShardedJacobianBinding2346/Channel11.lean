import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel11Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel11Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel11Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel11Block03
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel11Block04
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel11Block05
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel11Block06
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel11Block07

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem channel11 : ∀ a : Fin 16, channelOK 11 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨channelChecked11_00, channelChecked11_01, channelChecked11_02, channelChecked11_03, channelChecked11_04, channelChecked11_05, channelChecked11_06, channelChecked11_07, channelChecked11_08, channelChecked11_09, channelChecked11_10, channelChecked11_11, channelChecked11_12, channelChecked11_13, channelChecked11_14, channelChecked11_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
