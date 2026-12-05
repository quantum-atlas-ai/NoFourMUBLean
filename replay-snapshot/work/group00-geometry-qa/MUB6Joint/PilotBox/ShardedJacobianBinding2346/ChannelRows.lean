import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel03
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel04
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel05
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel06
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel07
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel08
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel09
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel10
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel11
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel12
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel13
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel14
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel15
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel16
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel17
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel18
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel19
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel20
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel21
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel22
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel23
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel24
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel25
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel26
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel27
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel28
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Channel29

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- Every original row has an exact verified block. -/
theorem allChannelBlocks (a : Fin 16) : ∀ i : Fin 30, channelOK i a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨channel00 a, channel01 a, channel02 a, channel03 a, channel04 a, channel05 a, channel06 a, channel07 a, channel08 a, channel09 a, channel10 a, channel11 a, channel12 a, channel13 a, channel14 a, channel15 a, channel16 a, channel17 a, channel18 a, channel19 a, channel20 a, channel21 a, channel22 a, channel23 a, channel24 a, channel25 a, channel26 a, channel27 a, channel28 a, channel29 a, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
