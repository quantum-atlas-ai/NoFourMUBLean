import KernelAtlas.X.SC175.PhysicalParts.Cell04_03.Part004
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

/-- At the published third, fourth and fifth bin indices 10, 1 and 10,
the original depth-three check consumes the hint stream from offset 866 to 7003. -/
theorem bin_10_1_10_checked :
    binL cfg t2cfg (leafLH labs2 labT2 408) 3
      (((((cfg.W0.add T1_4.v).add T2_3.v).add T3_10.v).add T4_1.v).add T5_10.v)
      T1_4 T2_3 T3_10 T4_1 T5_10 suffix866 = some suffix7003 :=
  ok_root_10_1_10

#print axioms bin_10_1_10_checked

run_cmd do
  for ax in ← Lean.collectAxioms ``bin_10_1_10_checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_03
