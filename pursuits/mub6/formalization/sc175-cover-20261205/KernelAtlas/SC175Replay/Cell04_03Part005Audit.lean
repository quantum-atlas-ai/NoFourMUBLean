import KernelAtlas.X.SC175.PhysicalParts.Cell04_03.Part005
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

/-- Branch 10 at the next published bin indices 10, 1 and 11 ends at hint offset 7835. -/
theorem bin_10_1_11_branch_10_checked :
    binL cfg t2cfg (leafLH labs2 labT2 408) 2
      (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_11.l.v)
      T1_4.l T2_3.r T3_10.l T4_1.r T5_11.l suffix7560 = some suffix7835 :=
  ok_root_10_1_11_b10

#print axioms bin_10_1_11_branch_10_checked

run_cmd do
  for name in #[``ok_root_10_1_11_b0, ``ok_root_10_1_11_b1, ``ok_root_10_1_11_b2,
      ``ok_root_10_1_11_b3, ``ok_root_10_1_11_b4, ``ok_root_10_1_11_b5,
      ``ok_root_10_1_11_b6, ``ok_root_10_1_11_b7, ``ok_root_10_1_11_b8,
      ``ok_root_10_1_11_b9, ``bin_10_1_11_branch_10_checked] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_03
