import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel10Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel10Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel10Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel10Block03
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel10Block04
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel10Block05
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel10Block06
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel10Block07

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem channel10 : ∀ a : Fin 16, channelOK 10 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨channelChecked10_00, channelChecked10_01, channelChecked10_02, channelChecked10_03, channelChecked10_04, channelChecked10_05, channelChecked10_06, channelChecked10_07, channelChecked10_08, channelChecked10_09, channelChecked10_10, channelChecked10_11, channelChecked10_12, channelChecked10_13, channelChecked10_14, channelChecked10_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
