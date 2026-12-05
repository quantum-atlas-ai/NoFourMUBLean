import KernelAtlas.X.SC175.L2Data
import KernelAtlas.Joint2K
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay
open NoFourMUBs.KernelAtlas

/-- The released multiplier excludes this pair of real labels with the physical U checker. -/
theorem pair0297U : jointUB tab cfg pq t2cfg tq2
    (labs2.getD 0 labD) (labs2.getD 297 labD) 696900163799649238166414615322591309133241 = true := by decide +kernel

#print axioms pair0297U
run_cmd do
  for ax in ← Lean.collectAxioms ``pair0297U do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175.PairReplay
