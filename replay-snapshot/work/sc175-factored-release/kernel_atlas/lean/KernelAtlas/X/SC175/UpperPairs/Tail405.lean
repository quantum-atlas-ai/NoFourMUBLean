import KernelAtlas.X.SC175.UpperPairs.Decision
import KernelAtlas.X.SC175.Rows2
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open Hadamard6 NoFourMUBs NoFourMUBs.StageC NoFourMUBs.KernelAtlas

theorem p405_405 : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 405 405 0x0 0x0 = true := by decide +kernel

theorem p405_406 : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 405 406 0x455bfac15d54ce6b9ad430dbe5e72d36bff 0x0 = true := by decide +kernel

theorem p405_407 : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 405 407 0x0 0x800016b68aad64f9e44c6adcacb2196a19e = true := by decide +kernel

#print axioms p405_405
run_cmd do
  for ax in ← Lean.collectAxioms ``p405_405 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
