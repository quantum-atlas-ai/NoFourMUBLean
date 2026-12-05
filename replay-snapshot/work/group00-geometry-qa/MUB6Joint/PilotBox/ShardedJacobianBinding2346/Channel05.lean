import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel05Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel05Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel05Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel05Block03
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel05Block04
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel05Block05
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel05Block06
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel05Block07

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem channel05 : ∀ a : Fin 16, channelOK 5 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨channelChecked05_00, channelChecked05_01, channelChecked05_02, channelChecked05_03, channelChecked05_04, channelChecked05_05, channelChecked05_06, channelChecked05_07, channelChecked05_08, channelChecked05_09, channelChecked05_10, channelChecked05_11, channelChecked05_12, channelChecked05_13, channelChecked05_14, channelChecked05_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
