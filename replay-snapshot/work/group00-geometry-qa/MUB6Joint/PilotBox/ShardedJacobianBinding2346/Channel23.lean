import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel23Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel23Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel23Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel23Block03
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel23Block04
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel23Block05
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel23Block06
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel23Block07

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem channel23 : ∀ a : Fin 16, channelOK 23 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨channelChecked23_00, channelChecked23_01, channelChecked23_02, channelChecked23_03, channelChecked23_04, channelChecked23_05, channelChecked23_06, channelChecked23_07, channelChecked23_08, channelChecked23_09, channelChecked23_10, channelChecked23_11, channelChecked23_12, channelChecked23_13, channelChecked23_14, channelChecked23_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
