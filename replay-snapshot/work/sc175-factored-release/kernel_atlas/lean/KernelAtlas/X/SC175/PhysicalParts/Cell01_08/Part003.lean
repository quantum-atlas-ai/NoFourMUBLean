import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_08.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_10_6_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_10.l.l T5_6.r.r suffix4467 = some suffix4500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_10.l.l T5_6.r.r ([0, 139, 487, 139, 43, 139, 1203, 139, 139, 151, 487, 43, 43, 139, 487, 139, 151, 139, 487, 139, 151, 139, 487, 139, 139, 151, 151, 139, 43, 139, 487, 139, 139] ++ tail) = some tail from by
      intro tail
      rfl) suffix4500
  | decide +kernel

theorem ok_root_7_10_6_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_10.l.r T5_6.r.l suffix4500 = some suffix4533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_10.l.r T5_6.r.l ([0, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139] ++ tail) = some tail from by
      intro tail
      rfl) suffix4533
  | decide +kernel

theorem ok_root_7_10_6_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_10.l.r T5_6.r.r suffix4533 = some suffix4566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_10.l.r T5_6.r.r ([0, 43, 43, 43, 43, 139, 43, 139, 43, 43, 43, 43, 43, 139, 43, 43, 43, 139, 43, 43, 43, 139, 139, 139, 43, 43, 43, 43, 43, 139, 43, 139, 43] ++ tail) = some tail from by
      intro tail
      rfl) suffix4566
  | decide +kernel

theorem ok_root_7_10_6_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.l.l T5_6.r.l suffix4566 = some suffix4599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.l.l T5_6.r.l ([0, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139] ++ tail) = some tail from by
      intro tail
      rfl) suffix4599
  | decide +kernel

theorem ok_root_7_10_6_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.l.l T5_6.r.r suffix4599 = some suffix4632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.l.l T5_6.r.r ([0, 139, 1203, 139, 139, 139, 1203, 139, 139, 139, 1203, 139, 139, 139, 1203, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 487, 139, 139, 139, 1203, 139, 139] ++ tail) = some tail from by
      intro tail
      rfl) suffix4632
  | decide +kernel

theorem ok_root_7_10_6_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.l.r T5_6.r.l suffix4632 = some suffix4665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.l.r T5_6.r.l ([0, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139] ++ tail) = some tail from by
      intro tail
      rfl) suffix4665
  | decide +kernel

theorem ok_root_7_10_6_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.l.r T5_6.r.r suffix4665 = some suffix4698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.l.r T5_6.r.r ([0, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139] ++ tail) = some tail from by
      intro tail
      rfl) suffix4698
  | decide +kernel

theorem ok_root_7_10_6_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.l.l T5_6.r.l suffix4698 = some suffix4731 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.l.l T5_6.r.l ([0, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139] ++ tail) = some tail from by
      intro tail
      rfl) suffix4731
  | decide +kernel

theorem ok_root_7_10_6_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.l.l T5_6.r.r suffix4731 = some suffix4764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.l.l T5_6.r.r ([0, 139, 1203, 139, 665240146848774042, 139, 1203, 139, 139, 139, 1203, 139, 151, 139, 1203, 139, 139, 1203, 1203, 139, 584052397299464034, 139, 1203, 139, 15314074598374346, 1203, 1203, 139, 1203, 139, 1203, 139, 139] ++ tail) = some tail from by
      intro tail
      rfl) suffix4764
  | decide +kernel

theorem ok_root_7_10_6_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.l.r T5_6.r.l suffix4764 = some suffix4790 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.l.r T5_6.r.l ([0, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139] ++ tail) = some tail from by
      intro tail
      rfl) suffix4790
  | decide +kernel

theorem ok_root_7_10_6_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.l.r T5_6.r.r suffix4790 = some suffix4819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.l.r T5_6.r.r ([0, 139, 548137820632381338, 139, 440042693662341018, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 466967671850661722, 139, 139, 139, 151, 139, 151, 139, 139, 139, 139] ++ tail) = some tail from by
      intro tail
      rfl) suffix4819
  | decide +kernel

theorem ok_root_7_10_6_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.l.l T5_6.r.l suffix4819 = some suffix4846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.l.l T5_6.r.l ([0, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139] ++ tail) = some tail from by
      intro tail
      rfl) suffix4846
  | decide +kernel

theorem ok_root_7_10_6_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.l.l T5_6.r.r suffix4846 = some suffix4872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.l.l T5_6.r.r ([0, 139, 1203, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 1203, 139, 139, 139, 1203, 139, 139, 139, 1203, 139, 139] ++ tail) = some tail from by
      intro tail
      rfl) suffix4872
  | decide +kernel

theorem ok_root_7_10_6_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.l.r T5_6.r.l suffix4872 = some suffix4880 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.l.r T5_6.r.l ([0, 139, 139, 139, 139, 139, 139, 139] ++ tail) = some tail from by
      intro tail
      rfl) suffix4880
  | decide +kernel

theorem ok_root_7_10_6_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.l.r T5_6.r.r suffix4880 = some suffix4897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.l.r T5_6.r.r ([0, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139] ++ tail) = some tail from by
      intro tail
      rfl) suffix4897
  | decide +kernel

theorem ok_root_7_10_6_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.r.l T4_10.l.l T5_6.r.l suffix4897 = some suffix4930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.r.l T4_10.l.l T5_6.r.l ([0, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 487, 151, 139, 139, 139, 139, 139, 139] ++ tail) = some tail from by
      intro tail
      rfl) suffix4930
  | decide +kernel

theorem ok_root_7_10_6_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.r.l T4_10.l.l T5_6.r.r suffix4930 = some suffix4963 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.r.l T4_10.l.l T5_6.r.r ([0, 139, 487, 139, 151, 139, 487, 139, 139, 151, 487, 139, 151, 139, 487, 139, 139, 487, 487, 139, 151, 139, 487, 139, 139, 487, 487, 151, 151, 487, 487, 139, 151] ++ tail) = some tail from by
      intro tail
      rfl) suffix4963
  | decide +kernel

theorem ok_root_7_10_6_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.r.l T4_10.l.r T5_6.r.l suffix4963 = some suffix4996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.r.l T4_10.l.r T5_6.r.l ([0, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139] ++ tail) = some tail from by
      intro tail
      rfl) suffix4996
  | decide +kernel

theorem ok_root_7_10_6_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.r.l T4_10.l.r T5_6.r.r suffix4996 = some suffix5029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.r.l T4_10.l.r T5_6.r.r ([0, 139, 139, 139, 43, 139, 139, 139, 139, 139, 43, 139, 43, 139, 139, 139, 43, 139, 151, 139, 151, 139, 139, 139, 139, 139, 151, 139, 151, 139, 139, 139, 139] ++ tail) = some tail from by
      intro tail
      rfl) suffix5029
  | decide +kernel

theorem ok_root_7_10_6_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.r.r T4_10.l.l T5_6.r.l suffix5029 = some suffix5062 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.r.r T4_10.l.l T5_6.r.l ([0, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139] ++ tail) = some tail from by
      intro tail
      rfl) suffix5062
  | decide +kernel

theorem ok_root_7_10_6_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.r.r T4_10.l.l T5_6.r.r suffix5062 = some suffix5095 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.r.r T4_10.l.l T5_6.r.r ([0, 139, 139, 139, 139, 139, 139, 139, 139, 139, 487, 139, 139, 139, 1203, 139, 139, 139, 1203, 139, 139, 139, 1203, 139, 139, 139, 487, 139, 139, 139, 1203, 139, 139] ++ tail) = some tail from by
      intro tail
      rfl) suffix5095
  | decide +kernel

theorem ok_root_7_10_6_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.r.r T4_10.l.r T5_6.r.l suffix5095 = some suffix5125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.r.r T4_10.l.r T5_6.r.l ([0, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139] ++ tail) = some tail from by
      intro tail
      rfl) suffix5125
  | decide +kernel

theorem ok_root_7_10_6_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.r.r T4_10.l.r T5_6.r.r suffix5125 = some suffix5158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.r.r T4_10.l.r T5_6.r.r ([0, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139] ++ tail) = some tail from by
      intro tail
      rfl) suffix5158
  | decide +kernel

theorem ok_root_7_10_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.r.v).add T4_10.l.v).add T5_6.r.v) T1_1.l T2_8.l T3_7.r T4_10.l T5_6.r suffix4252 = some suffix5158 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_8.l T3_7.r T4_10.l T5_6.r suffix4253 = some suffix5158
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4698)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4434)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4385)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4319)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4286)
            · exact ok_root_7_10_6_b5_b0
            · exact ok_root_7_10_6_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4352)
            · exact ok_root_7_10_6_b5_b2
            · exact ok_root_7_10_6_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4413)
            · exact ok_root_7_10_6_b5_b4
            · exact ok_root_7_10_6_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4433)
            · exact ok_root_7_10_6_b5_b6
            · exact ok_root_7_10_6_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4566)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4500)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4467)
            · exact ok_root_7_10_6_b5_b8
            · exact ok_root_7_10_6_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4533)
            · exact ok_root_7_10_6_b5_b10
            · exact ok_root_7_10_6_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4632)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4599)
            · exact ok_root_7_10_6_b5_b12
            · exact ok_root_7_10_6_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4665)
            · exact ok_root_7_10_6_b5_b14
            · exact ok_root_7_10_6_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4897)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4819)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4764)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4731)
            · exact ok_root_7_10_6_b5_b16
            · exact ok_root_7_10_6_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4790)
            · exact ok_root_7_10_6_b5_b18
            · exact ok_root_7_10_6_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4872)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4846)
            · exact ok_root_7_10_6_b5_b20
            · exact ok_root_7_10_6_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4880)
            · exact ok_root_7_10_6_b5_b22
            · exact ok_root_7_10_6_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5029)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4963)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4930)
            · exact ok_root_7_10_6_b5_b24
            · exact ok_root_7_10_6_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4996)
            · exact ok_root_7_10_6_b5_b26
            · exact ok_root_7_10_6_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5095)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5062)
            · exact ok_root_7_10_6_b5_b28
            · exact ok_root_7_10_6_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5125)
            · exact ok_root_7_10_6_b5_b30
            · exact ok_root_7_10_6_b5_b31

theorem ok_root_7_10_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.r.v).add T4_10.r.v).add T5_6.l.v) T1_1.l T2_8.l T3_7.r T4_10.r T5_6.l suffix5158 = some suffix5171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.r.v).add T4_10.r.v).add T5_6.l.v) T1_1.l T2_8.l T3_7.r T4_10.r T5_6.l ([0, 3291100280754540550, 0, 139, 139, 139, 139, 139, 139, 139, 2999695065326033982, 3361035521190032286, 2676737194979324810] ++ tail) = some tail from by
      intro tail
      rfl) suffix5171
  | decide +kernel

theorem ok_root_7_10_6_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_10.r.l T5_6.r.l suffix5172 = some suffix5183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_10.r.l T5_6.r.l ([0, 139, 139, 139, 151, 139, 139, 139, 139, 139, 139] ++ tail) = some tail from by
      intro tail
      rfl) suffix5183
  | decide +kernel

theorem ok_root_7_10_6_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_10.r.l T5_6.r.r suffix5183 = some suffix5199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_10.r.l T5_6.r.r ([0, 139, 139, 43, 151, 43, 139, 139, 139, 139, 139, 43, 151, 151, 139, 139] ++ tail) = some tail from by
      intro tail
      rfl) suffix5199
  | decide +kernel

theorem ok_root_7_10_6_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_10.r.r T5_6.r.l suffix5199 = some suffix5199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_10.r.r T5_6.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5199
  | decide +kernel

theorem ok_root_7_10_6_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_10.r.r T5_6.r.r suffix5199 = some suffix5200 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_10.r.r T5_6.r.r ([8009202911139682] ++ tail) = some tail from by
      intro tail
      rfl) suffix5200
  | decide +kernel

theorem ok_root_7_10_6_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_10.r.l T5_6.r.l suffix5200 = some suffix5201 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_10.r.l T5_6.r.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5201
  | decide +kernel

theorem ok_root_7_10_6_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_10.r.l T5_6.r.r suffix5201 = some suffix5202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_10.r.l T5_6.r.r ([816053613123563118] ++ tail) = some tail from by
      intro tail
      rfl) suffix5202
  | decide +kernel

theorem ok_root_7_10_6_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_10.r.r T5_6.r.l suffix5202 = some suffix5202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_10.r.r T5_6.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5202
  | decide +kernel

theorem ok_root_7_10_6_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_10.r.r T5_6.r.r suffix5202 = some suffix5202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_10.r.r T5_6.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5202
  | decide +kernel

theorem ok_root_7_10_6_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_10.r.l T5_6.r.l suffix5202 = some suffix5232 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_10.r.l T5_6.r.l ([0, 139, 139, 151, 151, 139, 139, 139, 139, 139, 151, 151, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 151, 151, 139, 139, 139, 139] ++ tail) = some tail from by
      intro tail
      rfl) suffix5232
  | decide +kernel

theorem ok_root_7_10_6_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_10.r.l T5_6.r.r suffix5232 = some suffix5265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_10.r.l T5_6.r.r ([0, 43, 43, 43, 43, 139, 43, 139, 43, 43, 43, 43, 43, 43, 43, 151, 43, 43, 43, 151, 43, 139, 43, 139, 43, 43, 43, 43, 43, 139, 43, 139, 43] ++ tail) = some tail from by
      intro tail
      rfl) suffix5265
  | decide +kernel

theorem ok_root_7_10_6_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_10.r.r T5_6.r.l suffix5265 = some suffix5266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_10.r.r T5_6.r.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5266
  | decide +kernel

theorem ok_root_7_10_6_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_10.r.r T5_6.r.r suffix5266 = some suffix5277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_10.r.r T5_6.r.r ([0, 43, 151, 43, 151, 43, 43, 151, 43, 151, 43] ++ tail) = some tail from by
      intro tail
      rfl) suffix5277
  | decide +kernel

theorem ok_root_7_10_6_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.r.l T5_6.r.l suffix5277 = some suffix5291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.r.l T5_6.r.l ([0, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139] ++ tail) = some tail from by
      intro tail
      rfl) suffix5291
  | decide +kernel

theorem ok_root_7_10_6_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.r.l T5_6.r.r suffix5291 = some suffix5319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.r.l T5_6.r.r ([0, 139, 139, 139, 139, 139, 139, 139, 43, 139, 151, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139] ++ tail) = some tail from by
      intro tail
      rfl) suffix5319
  | decide +kernel

theorem ok_root_7_10_6_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.r.r T5_6.r.l suffix5319 = some suffix5320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.r.r T5_6.r.l ([2101071883503777246] ++ tail) = some tail from by
      intro tail
      rfl) suffix5320
  | decide +kernel

theorem ok_root_7_10_6_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.r.r T5_6.r.r suffix5320 = some suffix5323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.r.r T5_6.r.r ([0, 1684352372078686070, 151] ++ tail) = some tail from by
      intro tail
      rfl) suffix5323
  | decide +kernel

theorem ok_root_7_10_6_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.r.l T5_6.r.l suffix5323 = some suffix5326 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.r.l T5_6.r.l ([0, 139, 139] ++ tail) = some tail from by
      intro tail
      rfl) suffix5326
  | decide +kernel

theorem ok_root_7_10_6_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.r.l T5_6.r.r suffix5326 = some suffix5335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.r.l T5_6.r.r ([0, 139, 151, 139, 139, 139, 151, 139, 139] ++ tail) = some tail from by
      intro tail
      rfl) suffix5335
  | decide +kernel

theorem ok_root_7_10_6_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.r.r T5_6.r.l suffix5335 = some suffix5335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.r.r T5_6.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5335
  | decide +kernel

theorem ok_root_7_10_6_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.r.r T5_6.r.r suffix5335 = some suffix5335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.r.r T5_6.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5335
  | decide +kernel

theorem ok_root_7_10_6_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.r.l T5_6.r.l suffix5335 = some suffix5336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.r.l T5_6.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix5336
  | decide +kernel

theorem ok_root_7_10_6_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.r.l T5_6.r.r suffix5336 = some suffix5338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.r.l T5_6.r.r ([0, 139] ++ tail) = some tail from by
      intro tail
      rfl) suffix5338
  | decide +kernel

theorem ok_root_7_10_6_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.r.r T5_6.r.l suffix5338 = some suffix5338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.r.r T5_6.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5338
  | decide +kernel

theorem ok_root_7_10_6_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.r.r T5_6.r.r suffix5338 = some suffix5338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.r.r T5_6.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5338
  | decide +kernel

theorem ok_root_7_10_6_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.r.l T4_10.r.l T5_6.r.l suffix5338 = some suffix5359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.r.l T4_10.r.l T5_6.r.l ([0, 139, 139, 139, 139, 139, 139, 139, 139, 151, 139, 139, 139, 139, 139, 139, 139, 151, 139, 139, 139] ++ tail) = some tail from by
      intro tail
      rfl) suffix5359
  | decide +kernel

theorem ok_root_7_10_6_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.r.l T4_10.r.l T5_6.r.r suffix5359 = some suffix5392 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.r.l T4_10.r.l T5_6.r.r ([0, 139, 43, 151, 43, 139, 139, 139, 139, 139, 43, 151, 43, 139, 43, 139, 43, 139, 151, 151, 151, 139, 139, 139, 139, 139, 151, 151, 151, 139, 139, 139, 139] ++ tail) = some tail from by
      intro tail
      rfl) suffix5392
  | decide +kernel

theorem ok_root_7_10_6_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.r.l T4_10.r.r T5_6.r.l suffix5392 = some suffix5393 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.r.l T4_10.r.r T5_6.r.l ([2091345882430780294] ++ tail) = some tail from by
      intro tail
      rfl) suffix5393
  | decide +kernel

theorem ok_root_7_10_6_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.r.l T4_10.r.r T5_6.r.r suffix5393 = some suffix5400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.r.l T4_10.r.r T5_6.r.r ([0, 151, 43, 151, 151, 151, 151] ++ tail) = some tail from by
      intro tail
      rfl) suffix5400
  | decide +kernel

theorem ok_root_7_10_6_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.r.r T4_10.r.l T5_6.r.l suffix5400 = some suffix5408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.r.r T4_10.r.l T5_6.r.l ([0, 139, 139, 139, 139, 139, 139, 139] ++ tail) = some tail from by
      intro tail
      rfl) suffix5408
  | decide +kernel

theorem ok_root_7_10_6_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.r.r T4_10.r.l T5_6.r.r suffix5408 = some suffix5428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.r.r T4_10.r.l T5_6.r.r ([0, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139] ++ tail) = some tail from by
      intro tail
      rfl) suffix5428
  | decide +kernel

theorem ok_root_7_10_6_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.r.r T4_10.r.r T5_6.r.l suffix5428 = some suffix5428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.r.r T4_10.r.r T5_6.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5428
  | decide +kernel

theorem ok_root_7_10_6_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.r.r T4_10.r.r T5_6.r.r suffix5428 = some suffix5429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.r.r T4_10.r.r T5_6.r.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5429
  | decide +kernel

theorem ok_root_7_10_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.r.v).add T4_10.r.v).add T5_6.r.v) T1_1.l T2_8.l T3_7.r T4_10.r T5_6.r suffix5171 = some suffix5429 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_8.l T3_7.r T4_10.r T5_6.r suffix5172 = some suffix5429
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5323)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5202)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5200)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5199)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5183)
            · exact ok_root_7_10_6_b7_b0
            · exact ok_root_7_10_6_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5199)
            · exact ok_root_7_10_6_b7_b2
            · exact ok_root_7_10_6_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5202)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5201)
            · exact ok_root_7_10_6_b7_b4
            · exact ok_root_7_10_6_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5202)
            · exact ok_root_7_10_6_b7_b6
            · exact ok_root_7_10_6_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5277)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5265)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5232)
            · exact ok_root_7_10_6_b7_b8
            · exact ok_root_7_10_6_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5266)
            · exact ok_root_7_10_6_b7_b10
            · exact ok_root_7_10_6_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5319)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5291)
            · exact ok_root_7_10_6_b7_b12
            · exact ok_root_7_10_6_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5320)
            · exact ok_root_7_10_6_b7_b14
            · exact ok_root_7_10_6_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5338)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5335)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5326)
            · exact ok_root_7_10_6_b7_b16
            · exact ok_root_7_10_6_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5335)
            · exact ok_root_7_10_6_b7_b18
            · exact ok_root_7_10_6_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5338)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5336)
            · exact ok_root_7_10_6_b7_b20
            · exact ok_root_7_10_6_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5338)
            · exact ok_root_7_10_6_b7_b22
            · exact ok_root_7_10_6_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5400)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5392)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5359)
            · exact ok_root_7_10_6_b7_b24
            · exact ok_root_7_10_6_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5393)
            · exact ok_root_7_10_6_b7_b26
            · exact ok_root_7_10_6_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5428)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5408)
            · exact ok_root_7_10_6_b7_b28
            · exact ok_root_7_10_6_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5428)
            · exact ok_root_7_10_6_b7_b30
            · exact ok_root_7_10_6_b7_b31

theorem ok_root_7_10_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_7.l.v).add T4_10.l.v).add T5_6.l.v) T1_1.l T2_8.r T3_7.l T4_10.l T5_6.l suffix5429 = some suffix5436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_7.l.v).add T4_10.l.v).add T5_6.l.v) T1_1.l T2_8.r T3_7.l T4_10.l T5_6.l ([0, 4215042872716705798, 4106850989016829958, 4610603528598262286, 4412388022276854326, 4610221457099026446, 4349056668081008678] ++ tail) = some tail from by
      intro tail
      rfl) suffix5436
  | decide +kernel

theorem ok_root_7_10_6_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.r.l T3_7.l.l T4_10.l.l T5_6.r.l suffix5437 = some suffix5438 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.r.l T3_7.l.l T4_10.l.l T5_6.r.l ([3990152874303307814] ++ tail) = some tail from by
      intro tail
      rfl) suffix5438
  | decide +kernel

theorem ok_root_7_10_6_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.r.l T3_7.l.l T4_10.l.l T5_6.r.r suffix5438 = some suffix5439 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.r.l T3_7.l.l T4_10.l.l T5_6.r.r ([3418151251536486854] ++ tail) = some tail from by
      intro tail
      rfl) suffix5439
  | decide +kernel

theorem ok_root_7_10_6_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.r.l T3_7.l.l T4_10.l.r T5_6.r.l suffix5439 = some suffix5440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.r.l T3_7.l.l T4_10.l.r T5_6.r.l ([3854939444420730886] ++ tail) = some tail from by
      intro tail
      rfl) suffix5440
  | decide +kernel

theorem ok_root_7_10_6_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.r.l T3_7.l.l T4_10.l.r T5_6.r.r suffix5440 = some suffix5441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.r.l T3_7.l.l T4_10.l.r T5_6.r.r ([3301136998087065870] ++ tail) = some tail from by
      intro tail
      rfl) suffix5441
  | decide +kernel

theorem ok_root_7_10_6_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.r.l T3_7.l.r T4_10.l.l T5_6.r.l suffix5441 = some suffix5474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.r.l T3_7.l.r T4_10.l.l T5_6.r.l ([0, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151] ++ tail) = some tail from by
      intro tail
      rfl) suffix5474
  | decide +kernel

theorem ok_root_7_10_6_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.r.l T3_7.l.r T4_10.l.l T5_6.r.r suffix5474 = some suffix5507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.r.l T3_7.l.r T4_10.l.l T5_6.r.r ([0, 151, 43, 43, 43, 151, 43, 43, 43, 487, 487, 43, 43, 487, 487, 151, 43, 151, 487, 43, 43, 151, 151, 151, 43, 487, 487, 151, 43, 151, 487, 151, 43] ++ tail) = some tail from by
      intro tail
      rfl) suffix5507
  | decide +kernel

theorem ok_root_7_10_6_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.r.l T3_7.l.r T4_10.l.r T5_6.r.l suffix5507 = some suffix5540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.r.l T3_7.l.r T4_10.l.r T5_6.r.l ([0, 151, 43, 151, 43, 151, 43, 151, 43, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151] ++ tail) = some tail from by
      intro tail
      rfl) suffix5540
  | decide +kernel

theorem ok_root_7_10_6_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.r.l T3_7.l.r T4_10.l.r T5_6.r.r suffix5540 = some suffix5573 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.r.l T3_7.l.r T4_10.l.r T5_6.r.r ([0, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43] ++ tail) = some tail from by
      intro tail
      rfl) suffix5573
  | decide +kernel

theorem ok_root_7_10_6_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.r.r T3_7.l.l T4_10.l.l T5_6.r.l suffix5573 = some suffix5574 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.r.r T3_7.l.l T4_10.l.l T5_6.r.l ([4260052445999235478] ++ tail) = some tail from by
      intro tail
      rfl) suffix5574
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_08
