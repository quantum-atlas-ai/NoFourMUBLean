import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel27Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel27Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel27Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel27Block03
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel27Block04
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel27Block05
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel27Block06
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel27Block07

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem channel27 : ∀ a : Fin 16, channelOK 27 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨channelChecked27_00, channelChecked27_01, channelChecked27_02, channelChecked27_03, channelChecked27_04, channelChecked27_05, channelChecked27_06, channelChecked27_07, channelChecked27_08, channelChecked27_09, channelChecked27_10, channelChecked27_11, channelChecked27_12, channelChecked27_13, channelChecked27_14, channelChecked27_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
