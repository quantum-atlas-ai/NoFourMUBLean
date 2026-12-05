import KernelAtlas.X.SC175.UpperPairs.Decision
import KernelAtlas.X.SC175.Rows2
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open Hadamard6 NoFourMUBs NoFourMUBs.StageC NoFourMUBs.KernelAtlas

theorem p406_406 : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 406 406 0x0 0x0 = true := by decide +kernel

theorem p406_407 : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 406 407 0x0 0x0 = true := by decide +kernel

#print axioms p406_406
run_cmd do
  for ax in ← Lean.collectAxioms ``p406_406 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
