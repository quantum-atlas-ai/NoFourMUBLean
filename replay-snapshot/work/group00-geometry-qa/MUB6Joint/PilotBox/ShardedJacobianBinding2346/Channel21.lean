import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel21Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel21Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel21Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel21Block03
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel21Block04
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel21Block05
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel21Block06
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel21Block07

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem channel21 : ∀ a : Fin 16, channelOK 21 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨channelChecked21_00, channelChecked21_01, channelChecked21_02, channelChecked21_03, channelChecked21_04, channelChecked21_05, channelChecked21_06, channelChecked21_07, channelChecked21_08, channelChecked21_09, channelChecked21_10, channelChecked21_11, channelChecked21_12, channelChecked21_13, channelChecked21_14, channelChecked21_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
