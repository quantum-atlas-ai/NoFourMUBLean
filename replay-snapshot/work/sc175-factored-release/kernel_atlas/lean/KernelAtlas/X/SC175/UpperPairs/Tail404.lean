import KernelAtlas.X.SC175.UpperPairs.Decision
import KernelAtlas.X.SC175.Rows2
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open Hadamard6 NoFourMUBs NoFourMUBs.StageC NoFourMUBs.KernelAtlas

theorem p404_404 : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 404 404 0x0 0x0 = true := by decide +kernel

theorem p404_405 : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 404 405 0x0 0x0 = true := by decide +kernel

theorem p404_406 : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 404 406 0x0 0x0 = true := by decide +kernel

theorem p404_407 : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 404 407 0x0 0x80001abe1464d3b8d63a97a565d11094677 = true := by decide +kernel

#print axioms p404_404
run_cmd do
  for ax in ← Lean.collectAxioms ``p404_404 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
