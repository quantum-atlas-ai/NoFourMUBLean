import KernelAtlas.X.SC175.UpperPairs.Decision
import KernelAtlas.X.SC175.Rows2
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open Hadamard6 NoFourMUBs NoFourMUBs.StageC NoFourMUBs.KernelAtlas

theorem p402_402 : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 402 402 0x0 0x0 = true := by decide +kernel

theorem p402_403 : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 402 403 0x0 0x0 = true := by decide +kernel

theorem p402_404 : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 402 404 0x0 0x0 = true := by decide +kernel

theorem p402_405 : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 402 405 0x0 0x800316160da1684007657bb3d7bd176164a = true := by decide +kernel

theorem p402_406 : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 402 406 0x6cc01a80c13e2b1d11b29b56b4423deed1e 0x0 = true := by decide +kernel

theorem p402_407 : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 402 407 0x0 0x0 = true := by decide +kernel

#print axioms p402_402
run_cmd do
  for ax in ← Lean.collectAxioms ``p402_402 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
