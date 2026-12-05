import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_02.Part005

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_8 : run_root_10 T4_8 suffix6019 = some suffix6019 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6019
  | decide +kernel

theorem ok_root_10_9 : run_root_10 T4_9 suffix6019 = some suffix6021 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_9 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix6021
  | decide +kernel

theorem ok_root_10_10 : run_root_10 T4_10 suffix6021 = some suffix6023 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_10 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix6023
  | decide +kernel

theorem ok_root_10_11 : run_root_10 T4_11 suffix6023 = some suffix6023 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6023
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix4945 = some suffix6023 := by
  have h12 : allH [] run_root_10 suffix6023 = some suffix6023 := rfl
  have h11 := prepend (f := run_root_10) ok_root_10_11 h12
  have h10 := prepend (f := run_root_10) ok_root_10_10 h11
  have h9 := prepend (f := run_root_10) ok_root_10_9 h10
  have h8 := prepend (f := run_root_10) ok_root_10_8 h9
  have h7 := prepend (f := run_root_10) ok_root_10_7 h8
  have h6 := prepend (f := run_root_10) ok_root_10_6 h7
  have h5 := prepend (f := run_root_10) ok_root_10_5 h6
  have h4 := prepend (f := run_root_10) ok_root_10_4 h5
  have h3 := prepend (f := run_root_10) ok_root_10_3 h4
  have h2 := prepend (f := run_root_10) ok_root_10_2 h3
  have h1 := prepend (f := run_root_10) ok_root_10_1 h2
  have h0 := prepend (f := run_root_10) ok_root_10_0 h1
  exact h0

theorem ok_root_11 : run_root T3_11 suffix6023 = some suffix6041 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([7725677744368594, 0, 0, 0, 0, 8097815531063826, 7574950734059690, 125982048941111754, 8212027419449186, 21, 21, 8730593255729418, 8071655237818146, 0, 7733280576746890, 0, 0, 7786967011372310] ++ tail) = some tail from by
      intro tail
      rfl) suffix6041
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_10.v).add T2_2.v) T1_10 T2_2 L3 L4 L5 suffix0 = some suffix6041 := by
  have h12 : allH [] run_root suffix6041 = some suffix6041 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_02
