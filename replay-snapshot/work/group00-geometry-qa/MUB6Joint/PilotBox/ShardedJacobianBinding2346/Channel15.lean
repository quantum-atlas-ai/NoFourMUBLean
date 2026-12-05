import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel15Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel15Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel15Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel15Block03
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel15Block04
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel15Block05
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel15Block06
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel15Block07

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem channel15 : ∀ a : Fin 16, channelOK 15 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨channelChecked15_00, channelChecked15_01, channelChecked15_02, channelChecked15_03, channelChecked15_04, channelChecked15_05, channelChecked15_06, channelChecked15_07, channelChecked15_08, channelChecked15_09, channelChecked15_10, channelChecked15_11, channelChecked15_12, channelChecked15_13, channelChecked15_14, channelChecked15_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
