import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel04Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel04Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel04Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel04Block03
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel04Block04
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel04Block05
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel04Block06
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel04Block07

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem channel04 : ∀ a : Fin 16, channelOK 4 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨channelChecked04_00, channelChecked04_01, channelChecked04_02, channelChecked04_03, channelChecked04_04, channelChecked04_05, channelChecked04_06, channelChecked04_07, channelChecked04_08, channelChecked04_09, channelChecked04_10, channelChecked04_11, channelChecked04_12, channelChecked04_13, channelChecked04_14, channelChecked04_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
