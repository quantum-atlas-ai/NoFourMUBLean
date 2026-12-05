import KernelAtlas.X.SC175.UpperPairs.Decision
import KernelAtlas.X.SC175.Rows2
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open Hadamard6 NoFourMUBs NoFourMUBs.StageC NoFourMUBs.KernelAtlas

theorem p400_400 : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 400 400 0x0 0x0 = true := by decide +kernel

theorem p400_401 : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 400 401 0x0 0x0 = true := by decide +kernel

theorem p400_402 : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 400 402 0x0 0x0 = true := by decide +kernel

theorem p400_403 : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 400 403 0x0 0x0 = true := by decide +kernel

theorem p400_404 : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 400 404 0x0 0x80366899b2bb801c46272fde9b3a43b9163 = true := by decide +kernel

theorem p400_405 : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 400 405 0x0 0x0 = true := by decide +kernel

theorem p400_406 : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 400 406 0x0 0x0 = true := by decide +kernel

theorem p400_407 : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 400 407 0x0 0x800014bad7ca6459ec125e9f85ee1a8b6cb = true := by decide +kernel

#print axioms p400_400
run_cmd do
  for ax in ← Lean.collectAxioms ``p400_400 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
