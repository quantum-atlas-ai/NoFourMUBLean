import KernelAtlas.X.SC175.SigmaData

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NoFourMUBs.KernelAtlas.X.SC175
open Hadamard6 NoFourMUBs.KernelAtlas

theorem e0OK_ : e0OK tabN e0q = true := by decide +kernel

/-- The released 64-bit complex grid passes every original Taylor and remainder check. -/
theorem sigmaGrid : epB tabN = true := by
  have h := e0OK_
  simp only [e0OK, Bool.and_eq_true] at h
  exact h.1.1

end NoFourMUBs.KernelAtlas.X.SC175
