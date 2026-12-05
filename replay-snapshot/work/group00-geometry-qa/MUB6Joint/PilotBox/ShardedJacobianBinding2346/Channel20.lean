import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel20Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel20Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel20Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel20Block03
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel20Block04
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel20Block05
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel20Block06
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel20Block07

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem channel20 : ∀ a : Fin 16, channelOK 20 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨channelChecked20_00, channelChecked20_01, channelChecked20_02, channelChecked20_03, channelChecked20_04, channelChecked20_05, channelChecked20_06, channelChecked20_07, channelChecked20_08, channelChecked20_09, channelChecked20_10, channelChecked20_11, channelChecked20_12, channelChecked20_13, channelChecked20_14, channelChecked20_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
