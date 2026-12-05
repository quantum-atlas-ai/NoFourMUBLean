import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel26Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel26Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel26Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel26Block03
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel26Block04
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel26Block05
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel26Block06
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel26Block07

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem channel26 : ∀ a : Fin 16, channelOK 26 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨channelChecked26_00, channelChecked26_01, channelChecked26_02, channelChecked26_03, channelChecked26_04, channelChecked26_05, channelChecked26_06, channelChecked26_07, channelChecked26_08, channelChecked26_09, channelChecked26_10, channelChecked26_11, channelChecked26_12, channelChecked26_13, channelChecked26_14, channelChecked26_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
