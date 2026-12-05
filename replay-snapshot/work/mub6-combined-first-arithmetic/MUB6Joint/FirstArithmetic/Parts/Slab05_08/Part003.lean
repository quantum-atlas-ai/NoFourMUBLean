import MUB6Joint.FirstArithmetic.Parts.Slab05_08.Part002

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab05_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_10 : run_root T3_10 suffix3188 = some suffix3211 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([4607885116135159466, 4608017271009158570, 0, 4607533427729437794, 4607894136405283566, 4607832409001399054, 4608443857154356570, 0, 21, 4608193229162201190, 21, 4608175473557938398, 4608690155946865582, 0, 0, 4212355599798132742, 4608927839797580118, 1876631657163790834, 5, 0, 4610076888783365094, 0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3211
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix3211 = some suffix3229 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([0, 0, 4608122851333685390, 4608707936457581494, 0, 0, 4068266851348258822, 4608945732094853302, 0, 2640845662911994966, 2047118592129899258, 0, 0, 0, 3083436470110702218, 0, 3011564410069731402, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3229
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_5.v).add T2_8.v) T1_5 T2_8 L3 L4 L5 suffix0 = some suffix3229 := by
  have h12 : allH [] run_root suffix3229 = some suffix3229 := rfl
  have h11 := prepend (f := run_root) ok_root_11 h12
  have h10 := prepend (f := run_root) ok_root_10 h11
  have h9 := prepend (f := run_root) ok_root_9 h10
  have h8 := prepend (f := run_root) ok_root_8 h9
  have h7 := prepend (f := run_root) ok_root_7 h8
  have h6 := prepend (f := run_root) ok_root_6 h7
  have h5 := prepend (f := run_root) ok_root_5 h6
  have h4 := prepend (f := run_root) ok_root_4 h5
  have h3 := prepend (f := run_root) ok_root_3 h4
  have h2 := prepend (f := run_root) ok_root_2 h3
  have h1 := prepend (f := run_root) ok_root_1 h2
  have h0 := prepend (f := run_root) ok_root_0 h1
  exact h0


end MUB6Joint.Seed0Native.Slab05_08
