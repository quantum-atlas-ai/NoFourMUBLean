import KernelAtlas.Seed1Check.ColorCertificate.Checks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.Seed1Check.ColorCertificate
theorem checkMasks0216 : rowsPass maskRow 216 8 = true := by decide +kernel

end NoFourMUBs.KernelAtlas.Seed1Check.ColorCertificate
