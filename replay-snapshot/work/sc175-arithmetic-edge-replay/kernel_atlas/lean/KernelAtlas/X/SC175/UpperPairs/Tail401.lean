import KernelAtlas.X.SC175.UpperPairs.Decision
import KernelAtlas.X.SC175.Rows2
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open Hadamard6 NoFourMUBs NoFourMUBs.StageC NoFourMUBs.KernelAtlas

theorem p401_401 : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 401 401 0x0 0x0 = true := by decide +kernel

theorem p401_402 : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 401 402 0x0 0x0 = true := by decide +kernel

theorem p401_403 : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 401 403 0x0 0x0 = true := by decide +kernel

theorem p401_404 : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 401 404 0x0 0x0 = true := by decide +kernel

theorem p401_405 : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 401 405 0x0 0x0 = true := by decide +kernel

theorem p401_406 : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 401 406 0x0 0x0 = true := by decide +kernel

theorem p401_407 : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 401 407 0x0 0x0 = true := by decide +kernel

#print axioms p401_401
run_cmd do
  for ax in ← Lean.collectAxioms ``p401_401 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
