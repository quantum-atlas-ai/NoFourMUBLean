import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_11.Part013

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8 : run_root T3_8 suffix13243 = some suffix13258 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([1732288358844996106, 277775719969332042, 21, 1606090855548983642, 52631086441699938, 0, 21, 0, 0, 8205415781100654, 684053741817867582, 0, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix13258
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix13258 = some suffix13265 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([7514588465834754, 0, 0, 3002197604554511898, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix13265
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix13265 = some suffix13276 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([7557890468916230, 7373671418228030, 21, 0, 1283196045026565002, 900066232315672106, 197593528459588022, 0, 1034972668240777222, 2597590571795763206, 2435565386825996450] ++ tail) = some tail from by
      intro tail
      rfl) suffix13276
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix13276 = some suffix13289 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([232894316583096318, 817748848494518054, 7258669550071638, 340945411489845246, 1165104099812908078, 7847066356840930, 7672119738693578, 7135524088549318, 7931261087176162, 3021234630742251802, 5, 1079345913014524338, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix13289
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_6.v).add T2_11.v) T1_6 T2_11 L3 L4 L5 suffix0 = some suffix13289 := by
  have h12 : allH [] run_root suffix13289 = some suffix13289 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_11
