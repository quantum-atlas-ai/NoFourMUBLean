import KernelAtlas.X.SC175.UpperPairs.Decision
import KernelAtlas.X.SC175.Rows2
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open Hadamard6 NoFourMUBs NoFourMUBs.StageC NoFourMUBs.KernelAtlas

theorem p403_403 : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 403 403 0x0 0x0 = true := by decide +kernel

theorem p403_404 : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 403 404 0x0 0x0 = true := by decide +kernel

theorem p403_405 : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 403 405 0x0 0x0 = true := by decide +kernel

theorem p403_406 : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 403 406 0x0 0x0 = true := by decide +kernel

theorem p403_407 : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 403 407 0x0 0x0 = true := by decide +kernel

#print axioms p403_403
run_cmd do
  for ax in ← Lean.collectAxioms ``p403_403 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
