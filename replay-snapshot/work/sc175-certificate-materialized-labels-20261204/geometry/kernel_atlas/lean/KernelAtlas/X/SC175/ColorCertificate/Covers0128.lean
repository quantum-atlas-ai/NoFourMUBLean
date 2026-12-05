import KernelAtlas.X.SC175.ColorCertificate.Checks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.ColorCertificate
theorem checkCovers0128 : rowsPass subsetCheck 128 64 = true := by decide +kernel
end NoFourMUBs.KernelAtlas.X.SC175.ColorCertificate
