import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel29Block00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel29Block01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel29Block02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel29Block03
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel29Block04
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel29Block05
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel29Block06
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel29Block07

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- The verified blocks cover every released column in this row. -/
theorem channel29 : ∀ a : Fin 16, channelOK 29 a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨channelChecked29_00, channelChecked29_01, channelChecked29_02, channelChecked29_03, channelChecked29_04, channelChecked29_05, channelChecked29_06, channelChecked29_07, channelChecked29_08, channelChecked29_09, channelChecked29_10, channelChecked29_11, channelChecked29_12, channelChecked29_13, channelChecked29_14, channelChecked29_15, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
