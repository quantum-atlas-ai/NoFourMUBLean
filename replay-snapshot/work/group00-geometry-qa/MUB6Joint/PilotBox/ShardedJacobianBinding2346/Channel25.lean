import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel25Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel25Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel25Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel25Block03
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel25Block04
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel25Block05
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel25Block06
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel25Block07

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem channel25 : ∀ a : Fin 16, channelOK 25 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨channelChecked25_00, channelChecked25_01, channelChecked25_02, channelChecked25_03, channelChecked25_04, channelChecked25_05, channelChecked25_06, channelChecked25_07, channelChecked25_08, channelChecked25_09, channelChecked25_10, channelChecked25_11, channelChecked25_12, channelChecked25_13, channelChecked25_14, channelChecked25_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
