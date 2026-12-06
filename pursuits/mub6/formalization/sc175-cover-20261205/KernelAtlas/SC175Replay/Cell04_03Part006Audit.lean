import KernelAtlas.X.SC175.PhysicalParts.Cell04_03.Part006
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

/-- Branch 18 at the published bin indices 10, 1 and 11 ends at hint offset 8930. -/
theorem bin_10_1_11_branch_18_checked :
    binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_11.l.v) T1_4.r T2_3.l T3_10.l T4_1.r T5_11.l suffix8330 = some suffix8930 :=
  ok_root_10_1_11_b18

#print axioms bin_10_1_11_branch_18_checked

run_cmd do
  for name in #[``ok_root_10_1_11_b11, ``ok_root_10_1_11_b12,
      ``ok_root_10_1_11_b13, ``ok_root_10_1_11_b14,
      ``ok_root_10_1_11_b15, ``ok_root_10_1_11_b16,
      ``ok_root_10_1_11_b17, ``ok_root_10_1_11_b18,
      ``bin_10_1_11_branch_18_checked] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_03
