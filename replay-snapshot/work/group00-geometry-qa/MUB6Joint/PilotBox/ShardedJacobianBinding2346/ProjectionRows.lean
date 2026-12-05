import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection00
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection01
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection02
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection03
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection04
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection05
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection06
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection07
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection08
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection09
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection10
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection11
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection12
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection13
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection14
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection15
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection16
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection17
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection18
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection19
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.Projection20

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346

/-- Every original row has an exact verified block. -/
theorem allProjectionBlocks (a : Fin 16) : ∀ i : Fin 21, projectionOK i a = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨projection00 a, projection01 a, projection02 a, projection03 a, projection04 a, projection05 a, projection06 a, projection07 a, projection08 a, projection09 a, projection10 a, projection11 a, projection12 a, projection13 a, projection14 a, projection15 a, projection16 a, projection17 a, projection18 a, projection19 a, projection20 a, True.intro⟩

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
