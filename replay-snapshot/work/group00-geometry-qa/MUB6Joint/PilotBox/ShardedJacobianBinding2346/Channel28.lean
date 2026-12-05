import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel28Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel28Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel28Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel28Block03
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel28Block04
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel28Block05
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel28Block06
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel28Block07

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem channel28 : ∀ a : Fin 16, channelOK 28 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨channelChecked28_00, channelChecked28_01, channelChecked28_02, channelChecked28_03, channelChecked28_04, channelChecked28_05, channelChecked28_06, channelChecked28_07, channelChecked28_08, channelChecked28_09, channelChecked28_10, channelChecked28_11, channelChecked28_12, channelChecked28_13, channelChecked28_14, channelChecked28_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
