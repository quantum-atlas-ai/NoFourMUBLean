import KernelAtlas.Seed1Check.ColorCertificate.Checks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.Seed1Check.ColorCertificate
theorem checkSym0528 : rowsPass symRow 528 16 = true := by decide +kernel

end NoFourMUBs.KernelAtlas.Seed1Check.ColorCertificate
