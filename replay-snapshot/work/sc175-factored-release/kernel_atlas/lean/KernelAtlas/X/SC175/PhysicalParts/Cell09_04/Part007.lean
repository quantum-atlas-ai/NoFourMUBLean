import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell09_04.Part006

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_0_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.l T2_4.l T3_9.r T4_0.l T5_1.r suffix7248 = some suffix7265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.l T2_4.l T3_9.r T4_0.l T5_1.r ([0, 1859225791898298650, 2219390617078716722, 2399385068508571714, 1364269637504682762, 2543429887505295106, 2876559920706651826, 2858510337791665802, 2399473029095180298, 2093113905802713698, 2516175331585645250, 2561299151166560666, 1859129035536358486, 2597283967335221354, 2975384026221500538, 2903396800718399450, 2561307947033311634] ++ tail) = some tail from by
      intro tail
      rfl) suffix7265
  | decide +kernel

theorem ok_root_9_0_1_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.r.l T4_0.r.l T5_1.l.l suffix7266 = some suffix7299 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.r.l T4_0.r.l T5_1.l.l ([0, 659, 215, 659, 215, 659, 659, 659, 659, 659, 215, 659, 215, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659] ++ tail) = some tail from by
      intro tail
      rfl) suffix7299
  | decide +kernel

theorem ok_root_9_0_1_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_9.r.l T4_0.r.l T5_1.l.r suffix7299 = some suffix7332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_9.r.l T4_0.r.l T5_1.l.r ([0, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 659, 215, 215, 215, 215, 215, 215, 215, 215, 215] ++ tail) = some tail from by
      intro tail
      rfl) suffix7332
  | decide +kernel

theorem ok_root_9_0_1_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.r.l T4_0.r.r T5_1.l.l suffix7332 = some suffix7344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.r.l T4_0.r.r T5_1.l.l ([0, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659] ++ tail) = some tail from by
      intro tail
      rfl) suffix7344
  | decide +kernel

theorem ok_root_9_0_1_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_9.r.l T4_0.r.r T5_1.l.r suffix7344 = some suffix7364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_9.r.l T4_0.r.r T5_1.l.r ([0, 215, 215, 659, 215, 215, 215, 659, 215, 215, 215, 659, 215, 5, 215, 215, 5, 215, 659, 215] ++ tail) = some tail from by
      intro tail
      rfl) suffix7364
  | decide +kernel

theorem ok_root_9_0_1_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.r.r T4_0.r.l T5_1.l.l suffix7364 = some suffix7375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.r.r T4_0.r.l T5_1.l.l ([0, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659] ++ tail) = some tail from by
      intro tail
      rfl) suffix7375
  | decide +kernel

theorem ok_root_9_0_1_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_9.r.r T4_0.r.l T5_1.l.r suffix7375 = some suffix7397 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_9.r.r T4_0.r.l T5_1.l.r ([0, 659, 215, 659, 215, 659, 215, 659, 215, 659, 659, 659, 659, 659, 5, 659, 5, 659, 215, 659, 215, 659] ++ tail) = some tail from by
      intro tail
      rfl) suffix7397
  | decide +kernel

theorem ok_root_9_0_1_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.r.r T4_0.r.r T5_1.l.l suffix7397 = some suffix7398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.r.r T4_0.r.r T5_1.l.l ([3326751405930191994] ++ tail) = some tail from by
      intro tail
      rfl) suffix7398
  | decide +kernel

theorem ok_root_9_0_1_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_9.r.r T4_0.r.r T5_1.l.r suffix7398 = some suffix7404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_9.r.r T4_0.r.r T5_1.l.r ([0, 659, 215, 659, 659, 659] ++ tail) = some tail from by
      intro tail
      rfl) suffix7404
  | decide +kernel

theorem ok_root_9_0_1_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_9.r.l T4_0.r.l T5_1.l.l suffix7404 = some suffix7437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_9.r.l T4_0.r.l T5_1.l.l ([0, 659, 215, 659, 215, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659] ++ tail) = some tail from by
      intro tail
      rfl) suffix7437
  | decide +kernel

theorem ok_root_9_0_1_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_9.r.l T4_0.r.l T5_1.l.r suffix7437 = some suffix7470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_9.r.l T4_0.r.l T5_1.l.r ([0, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 659, 215, 659, 215] ++ tail) = some tail from by
      intro tail
      rfl) suffix7470
  | decide +kernel

theorem ok_root_9_0_1_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_9.r.l T4_0.r.r T5_1.l.l suffix7470 = some suffix7495 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_9.r.l T4_0.r.r T5_1.l.l ([0, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659] ++ tail) = some tail from by
      intro tail
      rfl) suffix7495
  | decide +kernel

theorem ok_root_9_0_1_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_9.r.l T4_0.r.r T5_1.l.r suffix7495 = some suffix7528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_9.r.l T4_0.r.r T5_1.l.r ([0, 215, 215, 659, 215, 215, 215, 659, 215, 215, 215, 659, 215, 659, 215, 659, 215, 215, 215, 659, 215, 659, 215, 659, 215, 659, 215, 659, 215, 659, 215, 659, 659] ++ tail) = some tail from by
      intro tail
      rfl) suffix7528
  | decide +kernel

theorem ok_root_9_0_1_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_9.r.r T4_0.r.l T5_1.l.l suffix7528 = some suffix7559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_9.r.r T4_0.r.l T5_1.l.l ([0, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659] ++ tail) = some tail from by
      intro tail
      rfl) suffix7559
  | decide +kernel

theorem ok_root_9_0_1_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_9.r.r T4_0.r.l T5_1.l.r suffix7559 = some suffix7592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_9.r.r T4_0.r.l T5_1.l.r ([0, 659, 215, 659, 215, 659, 659, 659, 659, 659, 215, 659, 215, 659, 659, 659, 659, 659, 215, 659, 215, 659, 659, 659, 659, 659, 659, 659, 215, 659, 659, 659, 659] ++ tail) = some tail from by
      intro tail
      rfl) suffix7592
  | decide +kernel

theorem ok_root_9_0_1_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_9.r.r T4_0.r.r T5_1.l.l suffix7592 = some suffix7602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_9.r.r T4_0.r.r T5_1.l.l ([0, 659, 659, 659, 659, 659, 659, 659, 659, 659] ++ tail) = some tail from by
      intro tail
      rfl) suffix7602
  | decide +kernel

theorem ok_root_9_0_1_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_9.r.r T4_0.r.r T5_1.l.r suffix7602 = some suffix7630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_9.r.r T4_0.r.r T5_1.l.r ([0, 659, 215, 659, 659, 659, 659, 659, 215, 659, 659, 659, 659, 659, 659, 215, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659] ++ tail) = some tail from by
      intro tail
      rfl) suffix7630
  | decide +kernel

theorem ok_root_9_0_1_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_9.r.l T4_0.r.l T5_1.l.l suffix7630 = some suffix7631 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_9.r.l T4_0.r.l T5_1.l.l ([2856771008780573806] ++ tail) = some tail from by
      intro tail
      rfl) suffix7631
  | decide +kernel

theorem ok_root_9_0_1_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_9.r.l T4_0.r.l T5_1.l.r suffix7631 = some suffix7632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_9.r.l T4_0.r.l T5_1.l.r ([2848396329850248034] ++ tail) = some tail from by
      intro tail
      rfl) suffix7632
  | decide +kernel

theorem ok_root_9_0_1_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_9.r.l T4_0.r.r T5_1.l.l suffix7632 = some suffix7633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_9.r.l T4_0.r.r T5_1.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7633
  | decide +kernel

theorem ok_root_9_0_1_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_9.r.l T4_0.r.r T5_1.l.r suffix7633 = some suffix7634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_9.r.l T4_0.r.r T5_1.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7634
  | decide +kernel

theorem ok_root_9_0_1_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_9.r.r T4_0.r.l T5_1.l.l suffix7634 = some suffix7635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_9.r.r T4_0.r.l T5_1.l.l ([2226777294137990630] ++ tail) = some tail from by
      intro tail
      rfl) suffix7635
  | decide +kernel

theorem ok_root_9_0_1_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_9.r.r T4_0.r.l T5_1.l.r suffix7635 = some suffix7636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_9.r.r T4_0.r.l T5_1.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7636
  | decide +kernel

theorem ok_root_9_0_1_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_9.r.r T4_0.r.r T5_1.l.l suffix7636 = some suffix7637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_9.r.r T4_0.r.r T5_1.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7637
  | decide +kernel

theorem ok_root_9_0_1_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_9.r.r T4_0.r.r T5_1.l.r suffix7637 = some suffix7638 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_9.r.r T4_0.r.r T5_1.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7638
  | decide +kernel

theorem ok_root_9_0_1_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_9.r.l T4_0.r.l T5_1.l.l suffix7638 = some suffix7671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_9.r.l T4_0.r.l T5_1.l.l ([0, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 1215, 1215, 1215, 1215, 659, 659, 659, 659, 1215, 1215, 1215, 659, 659, 659, 659, 659] ++ tail) = some tail from by
      intro tail
      rfl) suffix7671
  | decide +kernel

theorem ok_root_9_0_1_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_9.r.l T4_0.r.l T5_1.l.r suffix7671 = some suffix7704 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_9.r.l T4_0.r.l T5_1.l.r ([0, 659, 215, 659, 215, 659, 215, 659, 215, 659, 215, 659, 215, 659, 659, 659, 215, 1215, 1215, 1215, 1215, 659, 5, 659, 1215, 1215, 1215, 1215, 1215, 659, 1215, 659, 659] ++ tail) = some tail from by
      intro tail
      rfl) suffix7704
  | decide +kernel

theorem ok_root_9_0_1_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_9.r.l T4_0.r.r T5_1.l.l suffix7704 = some suffix7705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_9.r.l T4_0.r.r T5_1.l.l ([3887308056173746914] ++ tail) = some tail from by
      intro tail
      rfl) suffix7705
  | decide +kernel

theorem ok_root_9_0_1_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_9.r.l T4_0.r.r T5_1.l.r suffix7705 = some suffix7706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_9.r.l T4_0.r.r T5_1.l.r ([3771027245959748034] ++ tail) = some tail from by
      intro tail
      rfl) suffix7706
  | decide +kernel

theorem ok_root_9_0_1_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_9.r.r T4_0.r.l T5_1.l.l suffix7706 = some suffix7732 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_9.r.r T4_0.r.l T5_1.l.l ([0, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659] ++ tail) = some tail from by
      intro tail
      rfl) suffix7732
  | decide +kernel

theorem ok_root_9_0_1_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_9.r.r T4_0.r.l T5_1.l.r suffix7732 = some suffix7762 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_9.r.r T4_0.r.l T5_1.l.r ([0, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 5, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659] ++ tail) = some tail from by
      intro tail
      rfl) suffix7762
  | decide +kernel

theorem ok_root_9_0_1_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_9.r.r T4_0.r.r T5_1.l.l suffix7762 = some suffix7763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_9.r.r T4_0.r.r T5_1.l.l ([3509467404801416138] ++ tail) = some tail from by
      intro tail
      rfl) suffix7763
  | decide +kernel

theorem ok_root_9_0_1_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_9.r.r T4_0.r.r T5_1.l.r suffix7763 = some suffix7781 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_9.r.r T4_0.r.r T5_1.l.r ([0, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659] ++ tail) = some tail from by
      intro tail
      rfl) suffix7781
  | decide +kernel

theorem ok_root_9_0_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.l T2_4.l T3_9.r T4_0.r T5_1.l suffix7265 = some suffix7781 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_4.l T3_9.r T4_0.r T5_1.l suffix7266 = some suffix7781
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7630)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7404)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7364)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7332)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7299)
            · exact ok_root_9_0_1_b6_b0
            · exact ok_root_9_0_1_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7344)
            · exact ok_root_9_0_1_b6_b2
            · exact ok_root_9_0_1_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7397)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7375)
            · exact ok_root_9_0_1_b6_b4
            · exact ok_root_9_0_1_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7398)
            · exact ok_root_9_0_1_b6_b6
            · exact ok_root_9_0_1_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7528)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7470)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7437)
            · exact ok_root_9_0_1_b6_b8
            · exact ok_root_9_0_1_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7495)
            · exact ok_root_9_0_1_b6_b10
            · exact ok_root_9_0_1_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7592)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7559)
            · exact ok_root_9_0_1_b6_b12
            · exact ok_root_9_0_1_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7602)
            · exact ok_root_9_0_1_b6_b14
            · exact ok_root_9_0_1_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7638)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7634)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7632)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7631)
            · exact ok_root_9_0_1_b6_b16
            · exact ok_root_9_0_1_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7633)
            · exact ok_root_9_0_1_b6_b18
            · exact ok_root_9_0_1_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7636)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7635)
            · exact ok_root_9_0_1_b6_b20
            · exact ok_root_9_0_1_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7637)
            · exact ok_root_9_0_1_b6_b22
            · exact ok_root_9_0_1_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7706)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7704)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7671)
            · exact ok_root_9_0_1_b6_b24
            · exact ok_root_9_0_1_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7705)
            · exact ok_root_9_0_1_b6_b26
            · exact ok_root_9_0_1_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7762)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7732)
            · exact ok_root_9_0_1_b6_b28
            · exact ok_root_9_0_1_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7763)
            · exact ok_root_9_0_1_b6_b30
            · exact ok_root_9_0_1_b6_b31

theorem ok_root_9_0_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_4.l T3_9.r T4_0.r T5_1.r suffix7781 = some suffix7974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_4.l T3_9.r T4_0.r T5_1.r ([0, 0, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 2651542667393898570, 0, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 2975766656452016218, 1832529649885092714, 17, 2724574293299042598, 5, 0, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 3083637542769575506, 0, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 3362790351106622978, 0, 215, 215, 215, 215, 659, 215, 215, 215, 215, 215, 659, 659, 215, 215, 215, 215, 215, 659, 659, 215, 215, 215, 215, 659, 659, 215, 2786567092987930450, 0, 215, 215, 215, 215, 659, 215, 215, 215, 215, 659, 215, 659, 215, 215, 215, 215, 659, 215, 215, 215, 215, 659, 215, 659, 5, 3047723094984738594, 2866955300575910562, 5, 5, 5, 5, 5, 5, 3389363528850094242, 3182505628648962026, 3681675704480667850, 3466056569421510658, 3047424028290873810, 2903440781308950714, 3398274237310441922, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7974
  | decide +kernel

theorem ok_root_9_0_1_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_0.l.l T5_1.l.l suffix7975 = some suffix8008 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_0.l.l T5_1.l.l ([0, 23, 3835308238361567238, 4230711177785384966, 4123107880887443462, 23, 23, 23, 23, 23, 3745183735300833286, 4059688844074541062, 3979010508096995334, 23, 23, 23, 23, 23, 23, 23, 4609267470574829582, 23, 23, 23, 23, 23, 4006330563578863622, 4500724665352134662, 4321116610969804806, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix8008
  | decide +kernel

theorem ok_root_9_0_1_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_0.l.l T5_1.l.r suffix8008 = some suffix8009 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_0.l.l T5_1.l.r ([3754410004307001878] ++ tail) = some tail from by
      intro tail
      rfl) suffix8009
  | decide +kernel

theorem ok_root_9_0_1_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_0.l.r T5_1.l.l suffix8009 = some suffix8038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_0.l.r T5_1.l.l ([0, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 21, 21, 21, 4203961864111611910, 21, 21, 1215, 1215, 1215, 1215, 23, 1215, 1215, 1215, 21, 21, 23, 4609021591993507942, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix8038
  | decide +kernel

theorem ok_root_9_0_1_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_0.l.r T5_1.l.r suffix8038 = some suffix8039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_0.l.r T5_1.l.r ([4564565356477169750] ++ tail) = some tail from by
      intro tail
      rfl) suffix8039
  | decide +kernel

theorem ok_root_9_0_1_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_0.l.l T5_1.l.l suffix8039 = some suffix8072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_0.l.l T5_1.l.l ([0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix8072
  | decide +kernel

theorem ok_root_9_0_1_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_0.l.l T5_1.l.r suffix8072 = some suffix8073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_0.l.l T5_1.l.r ([3344784748129231854] ++ tail) = some tail from by
      intro tail
      rfl) suffix8073
  | decide +kernel

theorem ok_root_9_0_1_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_0.l.r T5_1.l.l suffix8073 = some suffix8106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_0.l.r T5_1.l.l ([0, 23, 23, 1215, 1215, 23, 23, 659, 659, 23, 23, 21, 21, 23, 23, 21, 4429036283690033158, 23, 23, 1215, 1215, 23, 23, 23, 23, 23, 23, 21, 1215, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix8106
  | decide +kernel

theorem ok_root_9_0_1_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_0.l.r T5_1.l.r suffix8106 = some suffix8139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_0.l.r T5_1.l.r ([0, 1215, 3745429193507373526, 1215, 215, 3763549144957157702, 3466364346158981798, 659, 215, 4078432043642888198, 3934562785637539982, 4348261225187311622, 4258566923817828358, 23, 3700507546300539238, 4312443302506225670, 4051550822925025486, 1215, 3700234867802080094, 1215, 1215, 23, 3434680819352560682, 1215, 1215, 23, 3862364454320546342, 1215, 4222379745869578670, 23, 3619302015737185022, 1215, 3961311704869733022] ++ tail) = some tail from by
      intro tail
      rfl) suffix8139
  | decide +kernel

theorem ok_root_9_0_1_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_0.l.l T5_1.l.l suffix8139 = some suffix8140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_0.l.l T5_1.l.l ([4195262059735105542] ++ tail) = some tail from by
      intro tail
      rfl) suffix8140
  | decide +kernel

theorem ok_root_9_0_1_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_0.l.l T5_1.l.r suffix8140 = some suffix8141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_0.l.l T5_1.l.r ([3934580377521864846] ++ tail) = some tail from by
      intro tail
      rfl) suffix8141
  | decide +kernel

theorem ok_root_9_0_1_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_0.l.r T5_1.l.l suffix8141 = some suffix8142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_0.l.r T5_1.l.l ([4608793386678870054] ++ tail) = some tail from by
      intro tail
      rfl) suffix8142
  | decide +kernel

theorem ok_root_9_0_1_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_0.l.r T5_1.l.r suffix8142 = some suffix8143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_0.l.r T5_1.l.r ([4294402515675815942] ++ tail) = some tail from by
      intro tail
      rfl) suffix8143
  | decide +kernel

theorem ok_root_9_0_1_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_0.l.l T5_1.l.l suffix8143 = some suffix8144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_0.l.l T5_1.l.l ([4343651477344454370] ++ tail) = some tail from by
      intro tail
      rfl) suffix8144
  | decide +kernel

theorem ok_root_9_0_1_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_0.l.l T5_1.l.r suffix8144 = some suffix8145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_0.l.l T5_1.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix8145
  | decide +kernel

theorem ok_root_9_0_1_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_0.l.r T5_1.l.l suffix8145 = some suffix8164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_0.l.r T5_1.l.l ([0, 23, 21, 21, 23, 23, 21, 21, 23, 23, 21, 21, 23, 23, 23, 23, 23, 23, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix8164
  | decide +kernel

theorem ok_root_9_0_1_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_0.l.r T5_1.l.r suffix8164 = some suffix8165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_0.l.r T5_1.l.r ([4258602056331608318] ++ tail) = some tail from by
      intro tail
      rfl) suffix8165
  | decide +kernel

theorem ok_root_9_0_1_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_0.l.l T5_1.l.l suffix8165 = some suffix8198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_0.l.l T5_1.l.l ([0, 23, 4141270997956977198, 4608397434728801086, 4374886904979907278, 23, 23, 23, 23, 23, 4339490928300449862, 4608538240635126222, 4609126793358344414, 23, 23, 23, 23, 663, 3843857801337291938, 4356116759729321402, 87, 23, 23, 23, 23, 663, 13, 4608318270067483630, 4311766261711463294, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix8198
  | decide +kernel

theorem ok_root_9_0_1_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_0.l.l T5_1.l.r suffix8198 = some suffix8199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_0.l.l T5_1.l.r ([3682088527813239994] ++ tail) = some tail from by
      intro tail
      rfl) suffix8199
  | decide +kernel

theorem ok_root_9_0_1_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_0.l.r T5_1.l.l suffix8199 = some suffix8229 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_0.l.r T5_1.l.l ([0, 4607944951157900370, 4608529148742353750, 1215, 1215, 23, 1215, 1215, 1215, 21, 21, 21, 23, 4608792808136245886, 21, 21, 4598753000017049162, 4266220577373255082, 4607408733323466458, 4463917501101176330, 4346779999043655498, 4032244395608241794, 4607461364036966306, 1215, 4607892140424320242, 4491409264640775194, 4607962311792670122, 4266440260655650058, 21, 4464137188678514042] ++ tail) = some tail from by
      intro tail
      rfl) suffix8229
  | decide +kernel

theorem ok_root_9_0_1_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_0.l.r T5_1.l.r suffix8229 = some suffix8230 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_0.l.r T5_1.l.r ([4239919430308603018] ++ tail) = some tail from by
      intro tail
      rfl) suffix8230
  | decide +kernel

theorem ok_root_9_0_1_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_0.l.l T5_1.l.l suffix8230 = some suffix8263 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_0.l.l T5_1.l.l ([0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix8263
  | decide +kernel

theorem ok_root_9_0_1_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_0.l.l T5_1.l.r suffix8263 = some suffix8264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_0.l.l T5_1.l.r ([3281488063118198354] ++ tail) = some tail from by
      intro tail
      rfl) suffix8264
  | decide +kernel

theorem ok_root_9_0_1_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_0.l.r T5_1.l.l suffix8264 = some suffix8297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_0.l.r T5_1.l.l ([0, 23, 23, 1215, 1215, 23, 23, 23, 23, 23, 23, 23, 1215, 23, 23, 23, 23, 23, 23, 1215, 1215, 23, 23, 23, 23, 23, 23, 4607663485139375898, 4257178193746302538, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix8297
  | decide +kernel

theorem ok_root_9_0_1_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_0.l.r T5_1.l.r suffix8297 = some suffix8330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_0.l.r T5_1.l.r ([0, 23, 3682079732047062210, 1215, 1215, 23, 3407518484351190410, 1215, 1215, 23, 3817205312953828246, 1215, 4042068806881084326, 23, 23, 23, 3862074260878296146, 3636586854340122290, 3546822424400983610, 1215, 1215, 23, 3344327481037338330, 1215, 1215, 23, 13, 4014528772203951554, 3861793086549009754, 23, 23, 23, 3690805748390901242] ++ tail) = some tail from by
      intro tail
      rfl) suffix8330
  | decide +kernel

theorem ok_root_9_0_1_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.r T3_9.l.l T4_0.l.l T5_1.l.l suffix8330 = some suffix8331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.r T3_9.l.l T4_0.l.l T5_1.l.l ([4609196775153173030] ++ tail) = some tail from by
      intro tail
      rfl) suffix8331
  | decide +kernel

theorem ok_root_9_0_1_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.r T3_9.l.l T4_0.l.l T5_1.l.r suffix8331 = some suffix8332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.r T3_9.l.l T4_0.l.l T5_1.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix8332
  | decide +kernel

theorem ok_root_9_0_1_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.r T3_9.l.l T4_0.l.r T5_1.l.l suffix8332 = some suffix8333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.r T3_9.l.l T4_0.l.r T5_1.l.l ([4608344631998546878] ++ tail) = some tail from by
      intro tail
      rfl) suffix8333
  | decide +kernel

theorem ok_root_9_0_1_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.r T3_9.l.l T4_0.l.r T5_1.l.r suffix8333 = some suffix8334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.r T3_9.l.l T4_0.l.r T5_1.l.r ([4555285478514524694] ++ tail) = some tail from by
      intro tail
      rfl) suffix8334
  | decide +kernel

theorem ok_root_9_0_1_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.r T3_9.l.r T4_0.l.l T5_1.l.l suffix8334 = some suffix8360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.r T3_9.l.r T4_0.l.l T5_1.l.l ([0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix8360
  | decide +kernel

theorem ok_root_9_0_1_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.r T3_9.l.r T4_0.l.l T5_1.l.r suffix8360 = some suffix8361 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.r T3_9.l.r T4_0.l.l T5_1.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix8361
  | decide +kernel

theorem ok_root_9_0_1_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.r T3_9.l.r T4_0.l.r T5_1.l.l suffix8361 = some suffix8388 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.r T3_9.l.r T4_0.l.r T5_1.l.l ([0, 23, 23, 21, 21, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 21, 21, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix8388
  | decide +kernel

theorem ok_root_9_0_1_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.r T3_9.l.r T4_0.l.r T5_1.l.r suffix8388 = some suffix8389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.r T3_9.l.r T4_0.l.r T5_1.l.r ([4123177408571900978] ++ tail) = some tail from by
      intro tail
      rfl) suffix8389
  | decide +kernel

theorem ok_root_9_0_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.l T2_4.r T3_9.l T4_0.l T5_1.l suffix7974 = some suffix8389 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_4.r T3_9.l T4_0.l T5_1.l suffix7975 = some suffix8389
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8165)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8139)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8039)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8009)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8008)
            · exact ok_root_9_0_1_b8_b0
            · exact ok_root_9_0_1_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8038)
            · exact ok_root_9_0_1_b8_b2
            · exact ok_root_9_0_1_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8073)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8072)
            · exact ok_root_9_0_1_b8_b4
            · exact ok_root_9_0_1_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8106)
            · exact ok_root_9_0_1_b8_b6
            · exact ok_root_9_0_1_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8143)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8140)
            · exact ok_root_9_0_1_b8_b8
            · exact ok_root_9_0_1_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8142)
            · exact ok_root_9_0_1_b8_b10
            · exact ok_root_9_0_1_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8145)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8144)
            · exact ok_root_9_0_1_b8_b12
            · exact ok_root_9_0_1_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8164)
            · exact ok_root_9_0_1_b8_b14
            · exact ok_root_9_0_1_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8330)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8230)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8199)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8198)
            · exact ok_root_9_0_1_b8_b16
            · exact ok_root_9_0_1_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8229)
            · exact ok_root_9_0_1_b8_b18
            · exact ok_root_9_0_1_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8264)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8263)
            · exact ok_root_9_0_1_b8_b20
            · exact ok_root_9_0_1_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8297)
            · exact ok_root_9_0_1_b8_b22
            · exact ok_root_9_0_1_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8334)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8332)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8331)
            · exact ok_root_9_0_1_b8_b24
            · exact ok_root_9_0_1_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8333)
            · exact ok_root_9_0_1_b8_b26
            · exact ok_root_9_0_1_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8361)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8360)
            · exact ok_root_9_0_1_b8_b28
            · exact ok_root_9_0_1_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8388)
            · exact ok_root_9_0_1_b8_b30
            · exact ok_root_9_0_1_b8_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_04
