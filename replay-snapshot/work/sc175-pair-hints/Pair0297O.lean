import KernelAtlas.X.SC175.L2Data
import KernelAtlas.Joint2K
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay
open NoFourMUBs.KernelAtlas

/-- The released multiplier excludes this pair of real labels with the physical O checker. -/
theorem pair0297O : jointOB tab cfg pq t2cfg tq2
    (labs2.getD 0 labD) (labs2.getD 297 labD) 741814619904748319852900574366634322744209 = true := by decide +kernel

#print axioms pair0297O
run_cmd do
  for ax in ← Lean.collectAxioms ``pair0297O do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175.PairReplay
