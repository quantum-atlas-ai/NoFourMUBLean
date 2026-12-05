import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel01Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel01Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel01Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel01Block03
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel01Block04
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel01Block05
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel01Block06
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel01Block07

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem channel01 : ∀ a : Fin 16, channelOK 1 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨channelChecked01_00, channelChecked01_01, channelChecked01_02, channelChecked01_03, channelChecked01_04, channelChecked01_05, channelChecked01_06, channelChecked01_07, channelChecked01_08, channelChecked01_09, channelChecked01_10, channelChecked01_11, channelChecked01_12, channelChecked01_13, channelChecked01_14, channelChecked01_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
