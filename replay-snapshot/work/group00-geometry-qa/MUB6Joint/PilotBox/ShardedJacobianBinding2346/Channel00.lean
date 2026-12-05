import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel00Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel00Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel00Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel00Block03
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel00Block04
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel00Block05
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel00Block06
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel00Block07

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem channel00 : ∀ a : Fin 16, channelOK 0 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨channelChecked00_00, channelChecked00_01, channelChecked00_02, channelChecked00_03, channelChecked00_04, channelChecked00_05, channelChecked00_06, channelChecked00_07, channelChecked00_08, channelChecked00_09, channelChecked00_10, channelChecked00_11, channelChecked00_12, channelChecked00_13, channelChecked00_14, channelChecked00_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
