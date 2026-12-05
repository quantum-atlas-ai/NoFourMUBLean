import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_03.Part004

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_4_2 : run_root_9_4 T5_2 suffix4339 = some suffix4343 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_4 T5_2 ([0, 2679004069348214530, 2526180749113820314, 1805939730283484810] ++ tail) = some tail from by
      intro tail
      rfl) suffix4343
  | decide +kernel

theorem ok_root_9_4_3 : run_root_9_4 T5_3 suffix4343 = some suffix4343 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_4 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4343
  | decide +kernel

theorem ok_root_9_4_4 : run_root_9_4 T5_4 suffix4343 = some suffix4343 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_4 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4343
  | decide +kernel

theorem ok_root_9_4_5 : run_root_9_4 T5_5 suffix4343 = some suffix4343 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_4 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4343
  | decide +kernel

theorem ok_root_9_4_6 : run_root_9_4 T5_6 suffix4343 = some suffix4343 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_4 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4343
  | decide +kernel

theorem ok_root_9_4_7 : run_root_9_4 T5_7 suffix4343 = some suffix4343 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_4 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4343
  | decide +kernel

theorem ok_root_9_4_8 : run_root_9_4 T5_8 suffix4343 = some suffix4343 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_4 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4343
  | decide +kernel

theorem ok_root_9_4_9 : run_root_9_4 T5_9 suffix4343 = some suffix4343 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_4 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4343
  | decide +kernel

theorem ok_root_9_4_10 : run_root_9_4 T5_10 suffix4343 = some suffix4343 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_4 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4343
  | decide +kernel

theorem ok_root_9_4_11 : run_root_9_4 T5_11 suffix4343 = some suffix4344 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_4 T5_11 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4344
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix3640 = some suffix4344 := by
  have h12 : allH [] run_root_9_4 suffix4344 = some suffix4344 := rfl
  have h11 := prepend (f := run_root_9_4) ok_root_9_4_11 h12
  have h10 := prepend (f := run_root_9_4) ok_root_9_4_10 h11
  have h9 := prepend (f := run_root_9_4) ok_root_9_4_9 h10
  have h8 := prepend (f := run_root_9_4) ok_root_9_4_8 h9
  have h7 := prepend (f := run_root_9_4) ok_root_9_4_7 h8
  have h6 := prepend (f := run_root_9_4) ok_root_9_4_6 h7
  have h5 := prepend (f := run_root_9_4) ok_root_9_4_5 h6
  have h4 := prepend (f := run_root_9_4) ok_root_9_4_4 h5
  have h3 := prepend (f := run_root_9_4) ok_root_9_4_3 h4
  have h2 := prepend (f := run_root_9_4) ok_root_9_4_2 h3
  have h1 := prepend (f := run_root_9_4) ok_root_9_4_1 h2
  have h0 := prepend (f := run_root_9_4) ok_root_9_4_0 h1
  exact h0

theorem ok_root_9_5 : run_root_9 T4_5 suffix4344 = some suffix4354 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([0, 0, 1643811494262100558, 2121191866583597430, 360286278961047130, 17, 0, 2418428729717146094, 17, 3156491182814766466] ++ tail) = some tail from by
      intro tail
      rfl) suffix4354
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix4354 = some suffix4356 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([3228411132681699782, 2742390779789303814] ++ tail) = some tail from by
      intro tail
      rfl) suffix4356
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix4356 = some suffix4356 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4356
  | decide +kernel

theorem ok_root_9_8 : run_root_9 T4_8 suffix4356 = some suffix4356 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4356
  | decide +kernel

theorem ok_root_9_9 : run_root_9 T4_9 suffix4356 = some suffix4356 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4356
  | decide +kernel

theorem ok_root_9_10 : run_root_9 T4_10 suffix4356 = some suffix4358 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_10 ([4346576181003642570, 3580366127029095242] ++ tail) = some tail from by
      intro tail
      rfl) suffix4358
  | decide +kernel

theorem ok_root_9_11 : run_root_9 T4_11 suffix4358 = some suffix4358 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4358
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix3334 = some suffix4358 := by
  have h12 : allH [] run_root_9 suffix4358 = some suffix4358 := rfl
  have h11 := prepend (f := run_root_9) ok_root_9_11 h12
  have h10 := prepend (f := run_root_9) ok_root_9_10 h11
  have h9 := prepend (f := run_root_9) ok_root_9_9 h10
  have h8 := prepend (f := run_root_9) ok_root_9_8 h9
  have h7 := prepend (f := run_root_9) ok_root_9_7 h8
  have h6 := prepend (f := run_root_9) ok_root_9_6 h7
  have h5 := prepend (f := run_root_9) ok_root_9_5 h6
  have h4 := prepend (f := run_root_9) ok_root_9_4 h5
  have h3 := prepend (f := run_root_9) ok_root_9_3 h4
  have h2 := prepend (f := run_root_9) ok_root_9_2 h3
  have h1 := prepend (f := run_root_9) ok_root_9_1 h2
  have h0 := prepend (f := run_root_9) ok_root_9_0 h1
  exact h0

theorem ok_root_10 : run_root T3_10 suffix4358 = some suffix4379 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([0, 0, 8240506674514362, 99077201798666546, 0, 8056195929991450, 0, 17, 0, 2903974975234905938, 1715755957774378218, 17, 17, 990681973312522674, 1670039421873490418, 13, 3424635680228149746, 0, 2748911018177874810, 0, 2927344163964218878] ++ tail) = some tail from by
      intro tail
      rfl) suffix4379
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix4379 = some suffix4390 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([1697160804584921418, 2076086150094658042, 1787203381465843842, 13, 17, 17, 5, 17, 1832089843344943658, 2983502818953710606, 2668206864732236802] ++ tail) = some tail from by
      intro tail
      rfl) suffix4390
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_1.v).add T2_3.v) T1_1 T2_3 L3 L4 L5 suffix0 = some suffix4390 := by
  have h12 : allH [] run_root suffix4390 = some suffix4390 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_03
