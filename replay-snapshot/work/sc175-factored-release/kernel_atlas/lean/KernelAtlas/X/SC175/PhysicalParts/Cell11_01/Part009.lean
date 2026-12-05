import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell11_01.Part008

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_6 : run_root_10 T4_6 suffix9471 = some suffix9473 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_6 ([2767631270048241306, 2154288517218302410] ++ tail) = some tail from by
      intro tail
      rfl) suffix9473
  | decide +kernel

theorem ok_root_10_7 : run_root_10 T4_7 suffix9473 = some suffix9473 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9473
  | decide +kernel

theorem ok_root_10_8 : run_root_10 T4_8 suffix9473 = some suffix9473 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9473
  | decide +kernel

theorem ok_root_10_9 : run_root_10 T4_9 suffix9473 = some suffix9474 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_9 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9474
  | decide +kernel

theorem ok_root_10_10 : run_root_10 T4_10 suffix9474 = some suffix9477 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_10 ([5, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9477
  | decide +kernel

theorem ok_root_10_11 : run_root_10 T4_11 suffix9477 = some suffix9479 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_11 ([5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix9479
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix2555 = some suffix9479 := by
  have h12 : allH [] run_root_10 suffix9479 = some suffix9479 := rfl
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

theorem ok_root_11 : run_root T3_11 suffix9479 = some suffix9525 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([6926148215488142, 7268143987597046, 6080972221426626, 0, 0, 0, 1096371429760031594, 1804254607303948674, 25104057185974946, 1723691191371737570, 1142542121873938642, 1723040281109043482, 0, 744273421512210890, 1362330441918445434, 1280641981193647386, 6439744409794754, 6035712717461346, 583665198141798050, 547091846816330914, 1785175882642102386, 392908598889413130, 1159606543188744170, 906789959468316154, 0, 0, 1768788760338970538, 13, 0, 5, 1309351384709067890, 1245791718855406030, 1705166620247717498, 1407533607743910782, 0, 5, 2368900914783039806, 2627922075557295274, 5, 2495432684130531834, 2902589888496359306, 2208560531088538330, 1370086518663650846, 2336101576148238238, 1705239990079855958, 1363255573365137238] ++ tail) = some tail from by
      intro tail
      rfl) suffix9525
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_11.v).add T2_1.v) T1_11 T2_1 L3 L4 L5 suffix0 = some suffix9525 := by
  have h12 : allH [] run_root suffix9525 = some suffix9525 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_01
