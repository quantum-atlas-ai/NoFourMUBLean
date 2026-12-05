import KernelAtlas.X.SC175.SigmaData

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NoFourMUBs.KernelAtlas.X.SC175
open Hadamard6 NoFourMUBs.KernelAtlas

/-- Both released Gershgorin bounds at one matrix coordinate. -/
noncomputable def sigmaCell (p q : I6) : Bool :=
  decide (offRow tabN (frameOf tcfg2 tq2) sigq p q ≤ remQ tabN (frameOf tcfg2 tq2) sigq p q p q) &&
  decide (offCol tabN (frameOf tcfg2 tq2) sigq p q ≤ remQ tabN (frameOf tcfg2 tq2) sigq p q p q)

end NoFourMUBs.KernelAtlas.X.SC175
