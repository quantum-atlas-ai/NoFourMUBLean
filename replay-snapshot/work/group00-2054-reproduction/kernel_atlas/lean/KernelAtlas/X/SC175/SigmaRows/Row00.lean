import KernelAtlas.X.SC175.SigmaCell

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NoFourMUBs.KernelAtlas.X.SC175
open Hadamard6 NoFourMUBs.KernelAtlas

/-- Published row and column bound at the flattened coordinate (0,0). -/
theorem sigmaRow00 : sigmaCell (.inl 0) (.inl 0) = true := by decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175
