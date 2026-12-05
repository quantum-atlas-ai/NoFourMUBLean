import KernelAtlas.X.SC175.ColorCertificate.Checks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.ColorCertificate
theorem checkMasks0448 : rowsPass maskRow 448 8 = true := by decide +kernel
end NoFourMUBs.KernelAtlas.X.SC175.ColorCertificate
