import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_05.Part009

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_6_1_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.l.l T5_1.r.l suffix11349 = some suffix11371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.l.l T5_1.r.l ([0, 351, 63, 351, 63, 351, 351, 63, 351, 351, 63, 351, 351, 63, 351, 63, 351, 63, 351, 351, 63, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix11371
  | decide +kernel

theorem ok_root_2_6_1_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.l.l T5_1.r.r suffix11371 = some suffix11371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.l.l T5_1.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11371
  | decide +kernel

theorem ok_root_2_6_1_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.l.r T5_1.r.l suffix11371 = some suffix11389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.l.r T5_1.r.l ([0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix11389
  | decide +kernel

theorem ok_root_2_6_1_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.l.r T5_1.r.r suffix11389 = some suffix11389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.l.r T5_1.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11389
  | decide +kernel

theorem ok_root_2_6_1_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.l.l T5_1.r.l suffix11389 = some suffix11422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.l.l T5_1.r.l ([0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 63, 351, 351, 351, 351, 351, 351, 351, 63, 351, 351, 351, 351, 351, 351, 351, 63, 351, 351, 351, 63, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix11422
  | decide +kernel

theorem ok_root_2_6_1_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.l.l T5_1.r.r suffix11422 = some suffix11423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.l.l T5_1.r.r ([1967173894436323326] ++ tail) = some tail from by
      intro tail
      rfl) suffix11423
  | decide +kernel

theorem ok_root_2_6_1_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.l.r T5_1.r.l suffix11423 = some suffix11456 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.l.r T5_1.r.l ([0, 63, 351, 63, 431367677490654446, 351, 351, 63, 593497221126253774, 63, 63, 63, 63, 63, 351, 63, 63, 63, 351, 63, 63, 63, 351, 63, 351, 63, 63, 63, 63, 63, 63, 63, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix11456
  | decide +kernel

theorem ok_root_2_6_1_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.l.r T5_1.r.r suffix11456 = some suffix11457 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.l.r T5_1.r.r ([1124922045874572806] ++ tail) = some tail from by
      intro tail
      rfl) suffix11457
  | decide +kernel

theorem ok_root_2_6_1_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.l.l T5_1.r.l suffix11457 = some suffix11479 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.l.l T5_1.r.l ([0, 351, 63, 351, 351, 63, 351, 5, 63, 351, 351, 63, 845264412129886206, 351, 63, 63, 63, 63, 63, 351, 63, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix11479
  | decide +kernel

theorem ok_root_2_6_1_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.l.l T5_1.r.r suffix11479 = some suffix11480 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.l.l T5_1.r.r ([2218720681338609110] ++ tail) = some tail from by
      intro tail
      rfl) suffix11480
  | decide +kernel

theorem ok_root_2_6_1_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.l.r T5_1.r.l suffix11480 = some suffix11503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.l.r T5_1.r.l ([0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix11503
  | decide +kernel

theorem ok_root_2_6_1_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.l.r T5_1.r.r suffix11503 = some suffix11504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.l.r T5_1.r.r ([8127525759516518] ++ tail) = some tail from by
      intro tail
      rfl) suffix11504
  | decide +kernel

theorem ok_root_2_6_1_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.l.l T5_1.r.l suffix11504 = some suffix11537 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.l.l T5_1.r.l ([0, 351, 351, 63, 351, 351, 351, 63, 351, 351, 351, 63, 351, 351, 351, 63, 351, 351, 351, 63, 63, 351, 351, 63, 351, 351, 351, 63, 63, 351, 351, 63, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix11537
  | decide +kernel

theorem ok_root_2_6_1_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.l.l T5_1.r.r suffix11537 = some suffix11538 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.l.l T5_1.r.r ([2371825458770616174] ++ tail) = some tail from by
      intro tail
      rfl) suffix11538
  | decide +kernel

theorem ok_root_2_6_1_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.l.r T5_1.r.l suffix11538 = some suffix11571 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.l.r T5_1.r.l ([0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix11571
  | decide +kernel

theorem ok_root_2_6_1_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.l.r T5_1.r.r suffix11571 = some suffix11572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.l.r T5_1.r.r ([782416309736615670] ++ tail) = some tail from by
      intro tail
      rfl) suffix11572
  | decide +kernel

theorem ok_root_2_6_1_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.l.l T5_1.r.l suffix11572 = some suffix11579 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.l.l T5_1.r.l ([0, 351, 63, 63, 351, 63, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix11579
  | decide +kernel

theorem ok_root_2_6_1_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.l.l T5_1.r.r suffix11579 = some suffix11579 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.l.l T5_1.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11579
  | decide +kernel

theorem ok_root_2_6_1_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.l.r T5_1.r.l suffix11579 = some suffix11589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.l.r T5_1.r.l ([0, 63, 63, 63, 63, 63, 63, 63, 63, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix11589
  | decide +kernel

theorem ok_root_2_6_1_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.l.r T5_1.r.r suffix11589 = some suffix11589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.l.r T5_1.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11589
  | decide +kernel

theorem ok_root_2_6_1_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.l.l T5_1.r.l suffix11589 = some suffix11616 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.l.l T5_1.r.l ([0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 63, 351, 351, 351, 63, 351, 351, 351, 351, 351, 351, 63, 351, 351, 351, 351, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix11616
  | decide +kernel

theorem ok_root_2_6_1_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.l.l T5_1.r.r suffix11616 = some suffix11617 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.l.l T5_1.r.r ([2967324168481161214] ++ tail) = some tail from by
      intro tail
      rfl) suffix11617
  | decide +kernel

theorem ok_root_2_6_1_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.l.r T5_1.r.l suffix11617 = some suffix11648 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.l.r T5_1.r.l ([0, 63, 351, 63, 63, 63, 351, 63, 351, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 351, 351, 63, 2039635430065286734, 63, 63, 63, 63, 63, 63, 63, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix11648
  | decide +kernel

theorem ok_root_2_6_1_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.l.r T5_1.r.r suffix11648 = some suffix11649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.l.r T5_1.r.r ([2057536029120843358] ++ tail) = some tail from by
      intro tail
      rfl) suffix11649
  | decide +kernel

theorem ok_root_2_6_1_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.l.l T5_1.r.l suffix11649 = some suffix11656 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.l.l T5_1.r.l ([0, 63, 351, 63, 63, 63, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix11656
  | decide +kernel

theorem ok_root_2_6_1_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.l.l T5_1.r.r suffix11656 = some suffix11656 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.l.l T5_1.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11656
  | decide +kernel

theorem ok_root_2_6_1_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.l.r T5_1.r.l suffix11656 = some suffix11672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.l.r T5_1.r.l ([0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix11672
  | decide +kernel

theorem ok_root_2_6_1_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.l.r T5_1.r.r suffix11672 = some suffix11673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.l.r T5_1.r.r ([2237434325828115750] ++ tail) = some tail from by
      intro tail
      rfl) suffix11673
  | decide +kernel

theorem ok_root_2_6_1_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.l.l T5_1.r.l suffix11673 = some suffix11698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.l.l T5_1.r.l ([0, 351, 63, 63, 351, 351, 63, 351, 351, 63, 63, 351, 351, 63, 63, 351, 63, 351, 351, 63, 351, 63, 351, 63, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix11698
  | decide +kernel

theorem ok_root_2_6_1_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.l.l T5_1.r.r suffix11698 = some suffix11699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.l.l T5_1.r.r ([3164563765219826918] ++ tail) = some tail from by
      intro tail
      rfl) suffix11699
  | decide +kernel

theorem ok_root_2_6_1_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.l.r T5_1.r.l suffix11699 = some suffix11732 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.l.r T5_1.r.l ([0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix11732
  | decide +kernel

theorem ok_root_2_6_1_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.l.r T5_1.r.r suffix11732 = some suffix11733 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.l.r T5_1.r.r ([2408711822698880702] ++ tail) = some tail from by
      intro tail
      rfl) suffix11733
  | decide +kernel

theorem ok_root_2_6_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.r.v).add T4_6.l.v).add T5_1.r.v) T1_4.r T2_5.r T3_2.r T4_6.l T5_1.r suffix11348 = some suffix11733 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_5.r T3_2.r T4_6.l T5_1.r suffix11349 = some suffix11733
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11572)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11457)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11389)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11371)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11371)
            · exact ok_root_2_6_1_b29_b0
            · exact ok_root_2_6_1_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11389)
            · exact ok_root_2_6_1_b29_b2
            · exact ok_root_2_6_1_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11423)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11422)
            · exact ok_root_2_6_1_b29_b4
            · exact ok_root_2_6_1_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11456)
            · exact ok_root_2_6_1_b29_b6
            · exact ok_root_2_6_1_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11504)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11480)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11479)
            · exact ok_root_2_6_1_b29_b8
            · exact ok_root_2_6_1_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11503)
            · exact ok_root_2_6_1_b29_b10
            · exact ok_root_2_6_1_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11538)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11537)
            · exact ok_root_2_6_1_b29_b12
            · exact ok_root_2_6_1_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11571)
            · exact ok_root_2_6_1_b29_b14
            · exact ok_root_2_6_1_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11649)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11589)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11579)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11579)
            · exact ok_root_2_6_1_b29_b16
            · exact ok_root_2_6_1_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11589)
            · exact ok_root_2_6_1_b29_b18
            · exact ok_root_2_6_1_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11617)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11616)
            · exact ok_root_2_6_1_b29_b20
            · exact ok_root_2_6_1_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11648)
            · exact ok_root_2_6_1_b29_b22
            · exact ok_root_2_6_1_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11673)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11656)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11656)
            · exact ok_root_2_6_1_b29_b24
            · exact ok_root_2_6_1_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11672)
            · exact ok_root_2_6_1_b29_b26
            · exact ok_root_2_6_1_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11699)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11698)
            · exact ok_root_2_6_1_b29_b28
            · exact ok_root_2_6_1_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11732)
            · exact ok_root_2_6_1_b29_b30
            · exact ok_root_2_6_1_b29_b31

theorem ok_root_2_6_1_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.r.l T5_1.l.l suffix11734 = some suffix11762 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.r.l T5_1.l.l ([0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix11762
  | decide +kernel

theorem ok_root_2_6_1_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.r.l T5_1.l.r suffix11762 = some suffix11784 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.r.l T5_1.l.r ([0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix11784
  | decide +kernel

theorem ok_root_2_6_1_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.r.r T5_1.l.l suffix11784 = some suffix11785 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.r.r T5_1.l.l ([7084026862703622] ++ tail) = some tail from by
      intro tail
      rfl) suffix11785
  | decide +kernel

theorem ok_root_2_6_1_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.r.r T5_1.l.r suffix11785 = some suffix11786 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.r.r T5_1.l.r ([7339104357652202] ++ tail) = some tail from by
      intro tail
      rfl) suffix11786
  | decide +kernel

theorem ok_root_2_6_1_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.r.l T5_1.l.l suffix11786 = some suffix11819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.r.l T5_1.l.l ([0, 63, 63, 555, 63, 555, 63, 555, 555, 63, 63, 63, 63, 63, 63, 555, 63, 63, 63, 63, 63, 63, 63, 555, 63, 63, 63, 63, 63, 63, 63, 63, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix11819
  | decide +kernel

theorem ok_root_2_6_1_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.r.l T5_1.l.r suffix11819 = some suffix11852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.r.l T5_1.l.r ([0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix11852
  | decide +kernel

theorem ok_root_2_6_1_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.r.r T5_1.l.l suffix11852 = some suffix11853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.r.r T5_1.l.l ([6987428543673350] ++ tail) = some tail from by
      intro tail
      rfl) suffix11853
  | decide +kernel

theorem ok_root_2_6_1_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.r.r T5_1.l.r suffix11853 = some suffix11854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.r.r T5_1.l.r ([7356837942171442] ++ tail) = some tail from by
      intro tail
      rfl) suffix11854
  | decide +kernel

theorem ok_root_2_6_1_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.r.l T5_1.l.l suffix11854 = some suffix11855 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.r.l T5_1.l.l ([429587343754293254] ++ tail) = some tail from by
      intro tail
      rfl) suffix11855
  | decide +kernel

theorem ok_root_2_6_1_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.r.l T5_1.l.r suffix11855 = some suffix11872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.r.l T5_1.l.r ([0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix11872
  | decide +kernel

theorem ok_root_2_6_1_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.r.r T5_1.l.l suffix11872 = some suffix11872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.r.r T5_1.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11872
  | decide +kernel

theorem ok_root_2_6_1_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.r.r T5_1.l.r suffix11872 = some suffix11873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.r.r T5_1.l.r ([6952476216882258] ++ tail) = some tail from by
      intro tail
      rfl) suffix11873
  | decide +kernel

theorem ok_root_2_6_1_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.r.l T5_1.l.l suffix11873 = some suffix11902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.r.l T5_1.l.l ([0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix11902
  | decide +kernel

theorem ok_root_2_6_1_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.r.l T5_1.l.r suffix11902 = some suffix11935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.r.l T5_1.l.r ([0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix11935
  | decide +kernel

theorem ok_root_2_6_1_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.r.r T5_1.l.l suffix11935 = some suffix11936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.r.r T5_1.l.l ([204512966584823966] ++ tail) = some tail from by
      intro tail
      rfl) suffix11936
  | decide +kernel

theorem ok_root_2_6_1_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.r.r T5_1.l.r suffix11936 = some suffix11937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.r.r T5_1.l.r ([6847103237706874] ++ tail) = some tail from by
      intro tail
      rfl) suffix11937
  | decide +kernel

theorem ok_root_2_6_1_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.r.l T5_1.l.l suffix11937 = some suffix11965 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.r.l T5_1.l.l ([0, 63, 63, 555, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 555, 63, 63, 63, 555, 63, 63, 63, 63, 63, 63, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix11965
  | decide +kernel

theorem ok_root_2_6_1_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.r.l T5_1.l.r suffix11965 = some suffix11984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.r.l T5_1.l.r ([0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix11984
  | decide +kernel

theorem ok_root_2_6_1_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.r.r T5_1.l.l suffix11984 = some suffix11985 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.r.r T5_1.l.l ([539018561444491270] ++ tail) = some tail from by
      intro tail
      rfl) suffix11985
  | decide +kernel

theorem ok_root_2_6_1_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.r.r T5_1.l.r suffix11985 = some suffix11986 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.r.r T5_1.l.r ([8099828755657858] ++ tail) = some tail from by
      intro tail
      rfl) suffix11986
  | decide +kernel

theorem ok_root_2_6_1_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.r.l T5_1.l.l suffix11986 = some suffix12019 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.r.l T5_1.l.l ([0, 63, 63, 555, 63, 555, 63, 555, 63, 63, 63, 63, 63, 63, 63, 63, 63, 555, 63, 555, 63, 555, 63, 555, 555, 63, 63, 63, 63, 63, 63, 555, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix12019
  | decide +kernel

theorem ok_root_2_6_1_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.r.l T5_1.l.r suffix12019 = some suffix12052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.r.l T5_1.l.r ([0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix12052
  | decide +kernel

theorem ok_root_2_6_1_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.r.r T5_1.l.l suffix12052 = some suffix12053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.r.r T5_1.l.l ([665049059299422222] ++ tail) = some tail from by
      intro tail
      rfl) suffix12053
  | decide +kernel

theorem ok_root_2_6_1_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.r.r T5_1.l.r suffix12053 = some suffix12054 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.r.r T5_1.l.r ([8258321056011458] ++ tail) = some tail from by
      intro tail
      rfl) suffix12054
  | decide +kernel

theorem ok_root_2_6_1_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.r.l T5_1.l.l suffix12054 = some suffix12068 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.r.l T5_1.l.l ([0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix12068
  | decide +kernel

theorem ok_root_2_6_1_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.r.l T5_1.l.r suffix12068 = some suffix12087 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.r.l T5_1.l.r ([0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix12087
  | decide +kernel

theorem ok_root_2_6_1_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.r.r T5_1.l.l suffix12087 = some suffix12088 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.r.r T5_1.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix12088
  | decide +kernel

theorem ok_root_2_6_1_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.r.r T5_1.l.r suffix12088 = some suffix12089 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.r.r T5_1.l.r ([322705827670093830] ++ tail) = some tail from by
      intro tail
      rfl) suffix12089
  | decide +kernel

theorem ok_root_2_6_1_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.r.l T5_1.l.l suffix12089 = some suffix12119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.r.l T5_1.l.l ([0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix12119
  | decide +kernel

theorem ok_root_2_6_1_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.r.l T5_1.l.r suffix12119 = some suffix12152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.r.l T5_1.l.r ([0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix12152
  | decide +kernel

theorem ok_root_2_6_1_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.r.r T5_1.l.l suffix12152 = some suffix12153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.r.r T5_1.l.l ([1551449083342008326] ++ tail) = some tail from by
      intro tail
      rfl) suffix12153
  | decide +kernel

theorem ok_root_2_6_1_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.r.r T5_1.l.r suffix12153 = some suffix12154 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.r.r T5_1.l.r ([358655665641402374] ++ tail) = some tail from by
      intro tail
      rfl) suffix12154
  | decide +kernel

theorem ok_root_2_6_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.r.v).add T4_6.r.v).add T5_1.l.v) T1_4.r T2_5.r T3_2.r T4_6.r T5_1.l suffix11733 = some suffix12154 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_5.r T3_2.r T4_6.r T5_1.l suffix11734 = some suffix12154
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11937)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11854)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11786)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11784)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11762)
            · exact ok_root_2_6_1_b30_b0
            · exact ok_root_2_6_1_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11785)
            · exact ok_root_2_6_1_b30_b2
            · exact ok_root_2_6_1_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11852)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11819)
            · exact ok_root_2_6_1_b30_b4
            · exact ok_root_2_6_1_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11853)
            · exact ok_root_2_6_1_b30_b6
            · exact ok_root_2_6_1_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11873)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11872)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11855)
            · exact ok_root_2_6_1_b30_b8
            · exact ok_root_2_6_1_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11872)
            · exact ok_root_2_6_1_b30_b10
            · exact ok_root_2_6_1_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11935)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11902)
            · exact ok_root_2_6_1_b30_b12
            · exact ok_root_2_6_1_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11936)
            · exact ok_root_2_6_1_b30_b14
            · exact ok_root_2_6_1_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12054)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11986)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11984)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11965)
            · exact ok_root_2_6_1_b30_b16
            · exact ok_root_2_6_1_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11985)
            · exact ok_root_2_6_1_b30_b18
            · exact ok_root_2_6_1_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12052)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12019)
            · exact ok_root_2_6_1_b30_b20
            · exact ok_root_2_6_1_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12053)
            · exact ok_root_2_6_1_b30_b22
            · exact ok_root_2_6_1_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12089)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12087)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12068)
            · exact ok_root_2_6_1_b30_b24
            · exact ok_root_2_6_1_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12088)
            · exact ok_root_2_6_1_b30_b26
            · exact ok_root_2_6_1_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12152)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12119)
            · exact ok_root_2_6_1_b30_b28
            · exact ok_root_2_6_1_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12153)
            · exact ok_root_2_6_1_b30_b30
            · exact ok_root_2_6_1_b30_b31

theorem ok_root_2_6_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.r.v).add T4_6.r.v).add T5_1.r.v) T1_4.r T2_5.r T3_2.r T4_6.r T5_1.r suffix12154 = some suffix12261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.r.v).add T4_6.r.v).add T5_1.r.v) T1_4.r T2_5.r T3_2.r T4_6.r T5_1.r ([0, 7778994056096354, 7933066805635906, 431324032032787622, 7647125574916490, 319117854384575806, 0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 7691663932058586, 7216435419092874, 0, 63, 63, 0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 555, 63, 63, 63, 63, 63, 63, 63, 63, 1354807756621499542, 206592634229160314, 0, 63, 63, 63, 63, 0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 0, 63, 63, 63, 63, 63, 63, 639475959662891618] ++ tail) = some tail from by
      intro tail
      rfl) suffix12261
  | decide +kernel

theorem ok_root_2_6_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_5.v).add T3_2.v).add T4_6.v).add T5_1.v) T1_4 T2_5 T3_2 T4_6 T5_1 suffix7760 = some suffix12261 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_5 T3_2 T4_6 T5_1 suffix7761 = some suffix12261
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9222)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8216)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7875)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7872)
            · exact ok_root_2_6_1_b0
            · exact ok_root_2_6_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7875)
            · exact ok_root_2_6_1_b2
            · exact ok_root_2_6_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8208)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8201)
            · exact ok_root_2_6_1_b4
            · exact ok_root_2_6_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8215)
            · exact ok_root_2_6_1_b6
            · exact ok_root_2_6_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8414)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8412)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8406)
            · exact ok_root_2_6_1_b8
            · exact ok_root_2_6_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8414)
            · exact ok_root_2_6_1_b10
            · exact ok_root_2_6_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9209)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9067)
            · exact ok_root_2_6_1_b12
            · exact ok_root_2_6_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9218)
            · exact ok_root_2_6_1_b14
            · exact ok_root_2_6_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10072)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9332)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9328)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9327)
            · exact ok_root_2_6_1_b16
            · exact ok_root_2_6_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9332)
            · exact ok_root_2_6_1_b18
            · exact ok_root_2_6_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9912)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9904)
            · exact ok_root_2_6_1_b20
            · exact ok_root_2_6_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10069)
            · exact ok_root_2_6_1_b22
            · exact ok_root_2_6_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10308)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10299)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10294)
            · exact ok_root_2_6_1_b24
            · exact ok_root_2_6_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10307)
            · exact ok_root_2_6_1_b26
            · exact ok_root_2_6_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11733)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11348)
            · exact ok_root_2_6_1_b28
            · exact ok_root_2_6_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12154)
            · exact ok_root_2_6_1_b30
            · exact ok_root_2_6_1_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_05
