import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell08_02.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_4_11_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.l.l T5_11.l.r suffix2593 = some suffix2594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.l.l T5_11.l.r ([1033729563386977258] ++ tail) = some tail from by
      intro tail
      rfl) suffix2594
  | decide +kernel

theorem ok_root_1_4_11_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.l.r T5_11.l.l suffix2594 = some suffix2595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.l.r T5_11.l.l ([475626609928313194] ++ tail) = some tail from by
      intro tail
      rfl) suffix2595
  | decide +kernel

theorem ok_root_1_4_11_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.l.r T5_11.l.r suffix2595 = some suffix2596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.l.r T5_11.l.r ([736914149258304090] ++ tail) = some tail from by
      intro tail
      rfl) suffix2596
  | decide +kernel

theorem ok_root_1_4_11_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.l.l T5_11.l.l suffix2596 = some suffix2629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.l.l T5_11.l.l ([0, 631, 631, 631, 631, 631, 631, 335, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 335, 631, 631, 631, 335, 631, 631, 631, 631, 631, 631, 631, 335, 631] ++ tail) = some tail from by
      intro tail
      rfl) suffix2629
  | decide +kernel

theorem ok_root_1_4_11_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.l.l T5_11.l.r suffix2629 = some suffix2659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.l.l T5_11.l.r ([0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 675, 631, 675, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631] ++ tail) = some tail from by
      intro tail
      rfl) suffix2659
  | decide +kernel

theorem ok_root_1_4_11_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.l.r T5_11.l.l suffix2659 = some suffix2692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.l.r T5_11.l.l ([0, 335, 631, 335, 631, 335, 335, 335, 335, 631, 631, 335, 631, 335, 631, 335, 335, 335, 631, 335, 335, 335, 335, 335, 335, 335, 631, 335, 631, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix2692
  | decide +kernel

theorem ok_root_1_4_11_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.l.r T5_11.l.r suffix2692 = some suffix2725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.l.r T5_11.l.r ([0, 631, 631, 631, 675, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 675, 675, 675, 631, 631, 631, 675, 631, 631, 631, 675, 631, 631, 631, 631] ++ tail) = some tail from by
      intro tail
      rfl) suffix2725
  | decide +kernel

theorem ok_root_1_4_11_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.l.l T5_11.l.l suffix2725 = some suffix2726 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.l.l T5_11.l.l ([1141675689343195794] ++ tail) = some tail from by
      intro tail
      rfl) suffix2726
  | decide +kernel

theorem ok_root_1_4_11_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.l.l T5_11.l.r suffix2726 = some suffix2727 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.l.l T5_11.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2727
  | decide +kernel

theorem ok_root_1_4_11_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.l.r T5_11.l.l suffix2727 = some suffix2728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.l.r T5_11.l.l ([826951464264931378] ++ tail) = some tail from by
      intro tail
      rfl) suffix2728
  | decide +kernel

theorem ok_root_1_4_11_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.l.r T5_11.l.r suffix2728 = some suffix2729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.l.r T5_11.l.r ([1043194194056714586] ++ tail) = some tail from by
      intro tail
      rfl) suffix2729
  | decide +kernel

theorem ok_root_1_4_11_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.l.l T5_11.l.l suffix2729 = some suffix2761 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.l.l T5_11.l.l ([0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631] ++ tail) = some tail from by
      intro tail
      rfl) suffix2761
  | decide +kernel

theorem ok_root_1_4_11_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.l.l T5_11.l.r suffix2761 = some suffix2778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.l.l T5_11.l.r ([0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631] ++ tail) = some tail from by
      intro tail
      rfl) suffix2778
  | decide +kernel

theorem ok_root_1_4_11_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.l.r T5_11.l.l suffix2778 = some suffix2811 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.l.r T5_11.l.l ([0, 631, 631, 631, 631, 631, 631, 335, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 335, 631, 335, 335, 631, 631, 631, 631, 631, 631, 631, 631] ++ tail) = some tail from by
      intro tail
      rfl) suffix2811
  | decide +kernel

theorem ok_root_1_4_11_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.l.r T5_11.l.r suffix2811 = some suffix2841 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.l.r T5_11.l.r ([0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631] ++ tail) = some tail from by
      intro tail
      rfl) suffix2841
  | decide +kernel

theorem ok_root_1_4_11_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.l.l T5_11.l.l suffix2841 = some suffix2842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.l.l T5_11.l.l ([789981510332906766] ++ tail) = some tail from by
      intro tail
      rfl) suffix2842
  | decide +kernel

theorem ok_root_1_4_11_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.l.l T5_11.l.r suffix2842 = some suffix2843 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.l.l T5_11.l.r ([781211685296807430] ++ tail) = some tail from by
      intro tail
      rfl) suffix2843
  | decide +kernel

theorem ok_root_1_4_11_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.l.r T5_11.l.l suffix2843 = some suffix2844 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.l.r T5_11.l.l ([340131721427303282] ++ tail) = some tail from by
      intro tail
      rfl) suffix2844
  | decide +kernel

theorem ok_root_1_4_11_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.l.r T5_11.l.r suffix2844 = some suffix2845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.l.r T5_11.l.r ([394368233374751870] ++ tail) = some tail from by
      intro tail
      rfl) suffix2845
  | decide +kernel

theorem ok_root_1_4_11_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.l.l T5_11.l.l suffix2845 = some suffix2878 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.l.l T5_11.l.l ([0, 675, 675, 675, 675, 675, 675, 335, 631, 675, 675, 675, 631, 631, 631, 335, 631, 675, 675, 675, 675, 675, 675, 335, 675, 675, 675, 675, 675, 675, 675, 675, 675] ++ tail) = some tail from by
      intro tail
      rfl) suffix2878
  | decide +kernel

theorem ok_root_1_4_11_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.l.l T5_11.l.r suffix2878 = some suffix2911 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.l.l T5_11.l.r ([0, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 631, 675, 631, 631, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675] ++ tail) = some tail from by
      intro tail
      rfl) suffix2911
  | decide +kernel

theorem ok_root_1_4_11_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.l.r T5_11.l.l suffix2911 = some suffix2944 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.l.r T5_11.l.l ([0, 335, 675, 335, 335, 335, 335, 335, 335, 335, 675, 335, 675, 335, 335, 335, 335, 335, 675, 335, 675, 335, 335, 335, 335, 675, 675, 335, 675, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix2944
  | decide +kernel

theorem ok_root_1_4_11_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.l.r T5_11.l.r suffix2944 = some suffix2977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.l.r T5_11.l.r ([0, 675, 675, 675, 675, 675, 675, 335, 675, 675, 675, 675, 675, 631, 631, 631, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675] ++ tail) = some tail from by
      intro tail
      rfl) suffix2977
  | decide +kernel

theorem ok_root_1_4_11_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.l.l T5_11.l.l suffix2977 = some suffix2978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.l.l T5_11.l.l ([1181821065958431766] ++ tail) = some tail from by
      intro tail
      rfl) suffix2978
  | decide +kernel

theorem ok_root_1_4_11_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.l.l T5_11.l.r suffix2978 = some suffix2979 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.l.l T5_11.l.r ([1123494173077421382] ++ tail) = some tail from by
      intro tail
      rfl) suffix2979
  | decide +kernel

theorem ok_root_1_4_11_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.l.r T5_11.l.l suffix2979 = some suffix2980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.l.r T5_11.l.l ([808523674616715834] ++ tail) = some tail from by
      intro tail
      rfl) suffix2980
  | decide +kernel

theorem ok_root_1_4_11_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.l.r T5_11.l.r suffix2980 = some suffix2981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.l.r T5_11.l.r ([763698715805358978] ++ tail) = some tail from by
      intro tail
      rfl) suffix2981
  | decide +kernel

theorem ok_root_1_4_11_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.l.l T5_11.l.l suffix2981 = some suffix3014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.l.l T5_11.l.l ([0, 675, 631, 631, 631, 631, 631, 631, 631, 899, 675, 675, 631, 631, 631, 631, 631, 675, 675, 675, 675, 675, 675, 675, 675, 899, 675, 899, 675, 899, 675, 675, 675] ++ tail) = some tail from by
      intro tail
      rfl) suffix3014
  | decide +kernel

theorem ok_root_1_4_11_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.l.l T5_11.l.r suffix3014 = some suffix3040 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.l.l T5_11.l.r ([0, 675, 675, 631, 675, 631, 631, 631, 631, 631, 675, 631, 631, 631, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675] ++ tail) = some tail from by
      intro tail
      rfl) suffix3040
  | decide +kernel

theorem ok_root_1_4_11_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.l.r T5_11.l.l suffix3040 = some suffix3073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.l.r T5_11.l.l ([0, 675, 631, 675, 675, 335, 631, 335, 335, 899, 631, 899, 675, 631, 631, 631, 631, 675, 675, 675, 675, 335, 675, 335, 335, 899, 675, 899, 675, 675, 675, 899, 675] ++ tail) = some tail from by
      intro tail
      rfl) suffix3073
  | decide +kernel

theorem ok_root_1_4_11_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.l.r T5_11.l.r suffix3073 = some suffix3106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.l.r T5_11.l.r ([0, 631, 675, 675, 675, 631, 631, 631, 631, 631, 675, 675, 675, 631, 631, 631, 631, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 631, 675, 675, 675] ++ tail) = some tail from by
      intro tail
      rfl) suffix3106
  | decide +kernel

theorem ok_root_1_4_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_8.r T2_2.l T3_1.l T4_4.l T5_11.l suffix2591 = some suffix3106 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_2.l T3_1.l T4_4.l T5_11.l suffix2592 = some suffix3106
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2841)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2725)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2596)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2594)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2593)
            · exact ok_root_1_4_11_b16_b0
            · exact ok_root_1_4_11_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2595)
            · exact ok_root_1_4_11_b16_b2
            · exact ok_root_1_4_11_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2659)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2629)
            · exact ok_root_1_4_11_b16_b4
            · exact ok_root_1_4_11_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2692)
            · exact ok_root_1_4_11_b16_b6
            · exact ok_root_1_4_11_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2729)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2727)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2726)
            · exact ok_root_1_4_11_b16_b8
            · exact ok_root_1_4_11_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2728)
            · exact ok_root_1_4_11_b16_b10
            · exact ok_root_1_4_11_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2778)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2761)
            · exact ok_root_1_4_11_b16_b12
            · exact ok_root_1_4_11_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2811)
            · exact ok_root_1_4_11_b16_b14
            · exact ok_root_1_4_11_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2977)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2845)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2843)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2842)
            · exact ok_root_1_4_11_b16_b16
            · exact ok_root_1_4_11_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2844)
            · exact ok_root_1_4_11_b16_b18
            · exact ok_root_1_4_11_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2911)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2878)
            · exact ok_root_1_4_11_b16_b20
            · exact ok_root_1_4_11_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2944)
            · exact ok_root_1_4_11_b16_b22
            · exact ok_root_1_4_11_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2981)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2979)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2978)
            · exact ok_root_1_4_11_b16_b24
            · exact ok_root_1_4_11_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2980)
            · exact ok_root_1_4_11_b16_b26
            · exact ok_root_1_4_11_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3040)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3014)
            · exact ok_root_1_4_11_b16_b28
            · exact ok_root_1_4_11_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3073)
            · exact ok_root_1_4_11_b16_b30
            · exact ok_root_1_4_11_b16_b31

theorem ok_root_1_4_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_8.r T2_2.l T3_1.l T4_4.l T5_11.r suffix3106 = some suffix3235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_8.r T2_2.l T3_1.l T4_4.l T5_11.r ([0, 5, 5, 0, 675, 675, 675, 675, 675, 675, 675, 675, 631, 0, 675, 675, 675, 675, 631, 631, 675, 675, 675, 675, 675, 675, 675, 675, 631, 675, 675, 675, 5, 5, 0, 631, 675, 675, 631, 631, 675, 631, 631, 970582385374535222, 628695747658784006, 0, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 1785697551945998334, 0, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 1291004920102739966, 970995827650599966, 3794922778432380418, 0, 675, 675, 675, 631, 675, 675, 675, 675, 675, 631, 631, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 1678411682730221230] ++ tail) = some tail from by
      intro tail
      rfl) suffix3235
  | decide +kernel

theorem ok_root_1_4_11_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.r.l T5_11.l.l suffix3236 = some suffix3237 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.r.l T5_11.l.l ([61867216567539394] ++ tail) = some tail from by
      intro tail
      rfl) suffix3237
  | decide +kernel

theorem ok_root_1_4_11_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.r.l T5_11.l.r suffix3237 = some suffix3238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.r.l T5_11.l.r ([386117138127001650] ++ tail) = some tail from by
      intro tail
      rfl) suffix3238
  | decide +kernel

theorem ok_root_1_4_11_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.r.r T5_11.l.l suffix3238 = some suffix3239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.r.r T5_11.l.l ([8144838210147410] ++ tail) = some tail from by
      intro tail
      rfl) suffix3239
  | decide +kernel

theorem ok_root_1_4_11_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.r.r T5_11.l.r suffix3239 = some suffix3239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.r.r T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3239
  | decide +kernel

theorem ok_root_1_4_11_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.r.l T5_11.l.l suffix3239 = some suffix3272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.r.l T5_11.l.l ([0, 335, 134571023046546514, 335, 89921874846364190, 335, 335, 335, 335, 335, 251673426605904878, 207006720604688678, 207033065933975958, 335, 335, 335, 335, 335, 335, 335, 8514188259456006, 335, 335, 335, 335, 335, 675, 335, 26643030559691590, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix3272
  | decide +kernel

theorem ok_root_1_4_11_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.r.l T5_11.l.r suffix3272 = some suffix3303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.r.l T5_11.l.r ([0, 675, 332623621455353202, 125959399230411406, 675, 675, 927722174407249998, 981782816076058806, 359689328567260306, 440692446054061346, 234054603543417374, 631, 631, 1017759051243343878, 1035826114658521182, 675, 675, 731, 731, 335, 675, 731, 731, 675, 675, 143674910688941030, 233702802445046890, 631, 675, 720512971860111566, 747578412650434878] ++ tail) = some tail from by
      intro tail
      rfl) suffix3303
  | decide +kernel

theorem ok_root_1_4_11_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.r.r T5_11.l.l suffix3303 = some suffix3304 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.r.r T5_11.l.l ([648015830869438558] ++ tail) = some tail from by
      intro tail
      rfl) suffix3304
  | decide +kernel

theorem ok_root_1_4_11_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.r.r T5_11.l.r suffix3304 = some suffix3305 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.r.r T5_11.l.r ([747358390065951198] ++ tail) = some tail from by
      intro tail
      rfl) suffix3305
  | decide +kernel

theorem ok_root_1_4_11_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.r.l T5_11.l.l suffix3305 = some suffix3306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.r.l T5_11.l.l ([467266052783346962] ++ tail) = some tail from by
      intro tail
      rfl) suffix3306
  | decide +kernel

theorem ok_root_1_4_11_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.r.l T5_11.l.r suffix3306 = some suffix3307 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.r.l T5_11.l.r ([746457979246614234] ++ tail) = some tail from by
      intro tail
      rfl) suffix3307
  | decide +kernel

theorem ok_root_1_4_11_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.r.r T5_11.l.l suffix3307 = some suffix3308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.r.r T5_11.l.l ([170573835739943342] ++ tail) = some tail from by
      intro tail
      rfl) suffix3308
  | decide +kernel

theorem ok_root_1_4_11_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.r.r T5_11.l.r suffix3308 = some suffix3308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.r.r T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3308
  | decide +kernel

theorem ok_root_1_4_11_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.r.l T5_11.l.l suffix3308 = some suffix3341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.r.l T5_11.l.l ([0, 260777529021829782, 631, 342141097704878222, 333160260959285510, 335, 631, 335, 1211167630288695302, 395911931875037694, 631, 504270667076833286, 450289061412802670, 631, 631, 1, 1346187675242078214, 161373087659463786, 899, 26748747002155478, 161786212342829734, 335, 335, 335, 335, 899, 899, 179932715582230790, 296929402715902454, 631, 631, 1161470022448500742, 1089561953502523398] ++ tail) = some tail from by
      intro tail
      rfl) suffix3341
  | decide +kernel

theorem ok_root_1_4_11_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.r.l T5_11.l.r suffix3341 = some suffix3369 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.r.l T5_11.l.r ([0, 631, 5, 360164206365905318, 631, 631, 1161768729018445830, 1098867807804395526, 631, 631, 631, 631, 675, 675, 269802105705861982, 359812405267534838, 631, 631, 810629022182027294, 837668083258052790, 899, 899, 404927703876113102, 485922008081634182, 631, 631, 1008673065007689734, 954761759418691638] ++ tail) = some tail from by
      intro tail
      rfl) suffix3369
  | decide +kernel

theorem ok_root_1_4_11_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.r.r T5_11.l.l suffix3369 = some suffix3370 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.r.r T5_11.l.l ([1345801024972136454] ++ tail) = some tail from by
      intro tail
      rfl) suffix3370
  | decide +kernel

theorem ok_root_1_4_11_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.r.r T5_11.l.r suffix3370 = some suffix3371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.r.r T5_11.l.r ([1238206983455895558] ++ tail) = some tail from by
      intro tail
      rfl) suffix3371
  | decide +kernel

theorem ok_root_1_4_11_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.r.l T5_11.l.l suffix3371 = some suffix3372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.r.l T5_11.l.l ([7366597908207930] ++ tail) = some tail from by
      intro tail
      rfl) suffix3372
  | decide +kernel

theorem ok_root_1_4_11_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.r.l T5_11.l.r suffix3372 = some suffix3373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.r.l T5_11.l.r ([7542356517640834] ++ tail) = some tail from by
      intro tail
      rfl) suffix3373
  | decide +kernel

theorem ok_root_1_4_11_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.r.r T5_11.l.l suffix3373 = some suffix3374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.r.r T5_11.l.l ([7674143600940834] ++ tail) = some tail from by
      intro tail
      rfl) suffix3374
  | decide +kernel

theorem ok_root_1_4_11_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.r.r T5_11.l.r suffix3374 = some suffix3375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.r.r T5_11.l.r ([7814726453442626] ++ tail) = some tail from by
      intro tail
      rfl) suffix3375
  | decide +kernel

theorem ok_root_1_4_11_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.r.l T5_11.l.l suffix3375 = some suffix3408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.r.l T5_11.l.l ([0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 731, 335, 335, 335, 335, 335, 335, 335, 731, 335, 335, 335, 335, 335, 675, 335, 723, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix3408
  | decide +kernel

theorem ok_root_1_4_11_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.r.l T5_11.l.r suffix3408 = some suffix3441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.r.l T5_11.l.r ([0, 675, 675, 731, 731, 335, 675, 335, 675, 675, 675, 731, 731, 335, 675, 335, 675, 675, 675, 731, 731, 335, 675, 335, 675, 675, 675, 731, 675, 335, 675, 335, 675] ++ tail) = some tail from by
      intro tail
      rfl) suffix3441
  | decide +kernel

theorem ok_root_1_4_11_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.r.r T5_11.l.l suffix3441 = some suffix3472 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.r.r T5_11.l.l ([0, 335, 731, 335, 335, 335, 666267397472981182, 8426296023757670, 8487817160364974, 8610893944697374, 8698794803991086, 335, 335, 335, 792394583908388886, 723, 723, 723, 21, 335, 335, 335, 723, 723, 723, 723, 723, 335, 335, 335, 723] ++ tail) = some tail from by
      intro tail
      rfl) suffix3472
  | decide +kernel

theorem ok_root_1_4_11_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.r.r T5_11.l.r suffix3472 = some suffix3502 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.r.r T5_11.l.r ([0, 731, 731, 731, 731, 756374402593788150, 731, 731, 731, 44780282506834534, 731, 731, 864487207699566678, 936579822900818070, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731] ++ tail) = some tail from by
      intro tail
      rfl) suffix3502
  | decide +kernel

theorem ok_root_1_4_11_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.r.l T5_11.l.l suffix3502 = some suffix3503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.r.l T5_11.l.l ([403745066440832970] ++ tail) = some tail from by
      intro tail
      rfl) suffix3503
  | decide +kernel

theorem ok_root_1_4_11_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.r.l T5_11.l.r suffix3503 = some suffix3504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.r.l T5_11.l.r ([367909671756896562] ++ tail) = some tail from by
      intro tail
      rfl) suffix3504
  | decide +kernel

theorem ok_root_1_4_11_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.r.r T5_11.l.l suffix3504 = some suffix3505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.r.r T5_11.l.l ([25948473648354594] ++ tail) = some tail from by
      intro tail
      rfl) suffix3505
  | decide +kernel

theorem ok_root_1_4_11_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.r.r T5_11.l.r suffix3505 = some suffix3506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.r.r T5_11.l.r ([8109850936530562] ++ tail) = some tail from by
      intro tail
      rfl) suffix3506
  | decide +kernel

theorem ok_root_1_4_11_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.r.l T5_11.l.l suffix3506 = some suffix3539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.r.l T5_11.l.l ([0, 335, 675, 8277080068437050, 899, 335, 335, 335, 335, 899, 899, 899, 899, 335, 631, 335, 899, 899, 675, 723, 899, 335, 335, 335, 335, 899, 899, 899, 899, 335, 675, 335, 899] ++ tail) = some tail from by
      intro tail
      rfl) suffix3539
  | decide +kernel

theorem ok_root_1_4_11_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.r.l T5_11.l.r suffix3539 = some suffix3572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.r.l T5_11.l.r ([0, 675, 675, 899, 731, 631, 675, 675, 675, 899, 675, 899, 899, 631, 631, 899, 899, 675, 675, 731, 731, 675, 675, 675, 675, 675, 675, 899, 899, 675, 675, 899, 675] ++ tail) = some tail from by
      intro tail
      rfl) suffix3572
  | decide +kernel

theorem ok_root_1_4_11_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.r.r T5_11.l.l suffix3572 = some suffix3605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.r.r T5_11.l.l ([0, 8593533594440270, 8646267227951782, 107795656126845206, 161873941538034022, 335, 335, 1026361904929464326, 1035465758186893318, 8787185247523062, 71837476909486486, 305989172563669070, 342053068055302310, 1071380463526834182, 1035474760362725382, 1246932656094060550, 1247020539773526022, 723, 723, 723, 723, 335, 335, 723, 723, 723, 8321069089928242, 723, 8593559339061854, 723, 723, 723, 723] ++ tail) = some tail from by
      intro tail
      rfl) suffix3605
  | decide +kernel

theorem ok_root_1_4_11_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.r.r T5_11.l.r suffix3605 = some suffix3636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.r.r T5_11.l.r ([0, 44701375208100622, 152743639703884694, 206936231601459638, 765505039208411198, 801577679253483686, 1044578398964183046, 1044675044393709574, 188860543757455958, 287886821478634230, 369092180696092934, 981581046968193030, 927696112511963142, 1238110011709722630, 1229208288337260550, 731, 731, 8479029632111566, 731, 731, 731, 594280395517341862, 731, 899, 899, 8663867987137190, 53717361949152006, 899, 899, 801437173626384390, 792544211978801190] ++ tail) = some tail from by
      intro tail
      rfl) suffix3636
  | decide +kernel

theorem ok_root_1_4_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_8.r T2_2.l T3_1.l T4_4.r T5_11.l suffix3235 = some suffix3636 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_2.l T3_1.l T4_4.r T5_11.l suffix3236 = some suffix3636
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3371)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3305)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3239)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3238)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3237)
            · exact ok_root_1_4_11_b18_b0
            · exact ok_root_1_4_11_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3239)
            · exact ok_root_1_4_11_b18_b2
            · exact ok_root_1_4_11_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3303)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3272)
            · exact ok_root_1_4_11_b18_b4
            · exact ok_root_1_4_11_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3304)
            · exact ok_root_1_4_11_b18_b6
            · exact ok_root_1_4_11_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3308)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3307)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3306)
            · exact ok_root_1_4_11_b18_b8
            · exact ok_root_1_4_11_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3308)
            · exact ok_root_1_4_11_b18_b10
            · exact ok_root_1_4_11_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3369)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3341)
            · exact ok_root_1_4_11_b18_b12
            · exact ok_root_1_4_11_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3370)
            · exact ok_root_1_4_11_b18_b14
            · exact ok_root_1_4_11_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3502)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3375)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3373)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3372)
            · exact ok_root_1_4_11_b18_b16
            · exact ok_root_1_4_11_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3374)
            · exact ok_root_1_4_11_b18_b18
            · exact ok_root_1_4_11_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3441)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3408)
            · exact ok_root_1_4_11_b18_b20
            · exact ok_root_1_4_11_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3472)
            · exact ok_root_1_4_11_b18_b22
            · exact ok_root_1_4_11_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3506)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3504)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3503)
            · exact ok_root_1_4_11_b18_b24
            · exact ok_root_1_4_11_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3505)
            · exact ok_root_1_4_11_b18_b26
            · exact ok_root_1_4_11_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3572)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3539)
            · exact ok_root_1_4_11_b18_b28
            · exact ok_root_1_4_11_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3605)
            · exact ok_root_1_4_11_b18_b30
            · exact ok_root_1_4_11_b18_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_02
