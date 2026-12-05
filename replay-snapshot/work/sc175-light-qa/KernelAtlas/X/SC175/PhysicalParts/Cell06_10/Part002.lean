import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_10.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_8_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.l.v) T1_6.l T2_10.r T3_7.r T4_8.r T5_1.l suffix2891 = some suffix2896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.l.v) T1_6.l T2_10.r T3_7.r T4_8.r T5_1.l ([0, 6978709541156762, 7269452537112354, 21, 89094788710206458] ++ tail) = some tail from by
      intro tail
      rfl) suffix2896
  | decide +kernel

theorem ok_root_7_8_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.r.v) T1_6.l T2_10.r T3_7.r T4_8.r T5_1.r suffix2896 = some suffix2897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.r.v) T1_6.l T2_10.r T3_7.r T4_8.r T5_1.r ([17671346836801042] ++ tail) = some tail from by
      intro tail
      rfl) suffix2897
  | decide +kernel

theorem ok_root_7_8_1_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.l.l T5_1.l.l suffix2898 = some suffix2899 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.l.l T5_1.l.l ([3279445149492969478] ++ tail) = some tail from by
      intro tail
      rfl) suffix2899
  | decide +kernel

theorem ok_root_7_8_1_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.l.l T5_1.l.r suffix2899 = some suffix2900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.l.l T5_1.l.r ([3342843230074216454] ++ tail) = some tail from by
      intro tail
      rfl) suffix2900
  | decide +kernel

theorem ok_root_7_8_1_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.l.r T5_1.l.l suffix2900 = some suffix2901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.l.r T5_1.l.l ([2666569044541243398] ++ tail) = some tail from by
      intro tail
      rfl) suffix2901
  | decide +kernel

theorem ok_root_7_8_1_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.l.r T5_1.l.r suffix2901 = some suffix2902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.l.r T5_1.l.r ([2856142595554959366] ++ tail) = some tail from by
      intro tail
      rfl) suffix2902
  | decide +kernel

theorem ok_root_7_8_1_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.l.l T5_1.l.l suffix2902 = some suffix2935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.l.l T5_1.l.l ([0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix2935
  | decide +kernel

theorem ok_root_7_8_1_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.l.l T5_1.l.r suffix2935 = some suffix2965 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.l.l T5_1.l.r ([0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 1255, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix2965
  | decide +kernel

theorem ok_root_7_8_1_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.l.r T5_1.l.l suffix2965 = some suffix2998 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.l.r T5_1.l.l ([0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix2998
  | decide +kernel

theorem ok_root_7_8_1_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.l.r T5_1.l.r suffix2998 = some suffix3031 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.l.r T5_1.l.r ([0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix3031
  | decide +kernel

theorem ok_root_7_8_1_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.l.l T5_1.l.l suffix3031 = some suffix3032 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.l.l T5_1.l.l ([3153656707027402758] ++ tail) = some tail from by
      intro tail
      rfl) suffix3032
  | decide +kernel

theorem ok_root_7_8_1_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.l.l T5_1.l.r suffix3032 = some suffix3033 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.l.l T5_1.l.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3033
  | decide +kernel

theorem ok_root_7_8_1_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.l.r T5_1.l.l suffix3033 = some suffix3034 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.l.r T5_1.l.l ([2495801788979773446] ++ tail) = some tail from by
      intro tail
      rfl) suffix3034
  | decide +kernel

theorem ok_root_7_8_1_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.l.r T5_1.l.r suffix3034 = some suffix3035 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.l.r T5_1.l.r ([2739343742995005446] ++ tail) = some tail from by
      intro tail
      rfl) suffix3035
  | decide +kernel

theorem ok_root_7_8_1_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.l.l T5_1.l.l suffix3035 = some suffix3067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.l.l T5_1.l.l ([0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 735, 507, 507, 507, 507, 507, 507, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix3067
  | decide +kernel

theorem ok_root_7_8_1_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.l.l T5_1.l.r suffix3067 = some suffix3084 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.l.l T5_1.l.r ([0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix3084
  | decide +kernel

theorem ok_root_7_8_1_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.l.r T5_1.l.l suffix3084 = some suffix3117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.l.r T5_1.l.l ([0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix3117
  | decide +kernel

theorem ok_root_7_8_1_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.l.r T5_1.l.r suffix3117 = some suffix3147 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.l.r T5_1.l.r ([0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix3147
  | decide +kernel

theorem ok_root_7_8_1_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.l.l T5_1.l.l suffix3147 = some suffix3148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.l.l T5_1.l.l ([3716258733905527142] ++ tail) = some tail from by
      intro tail
      rfl) suffix3148
  | decide +kernel

theorem ok_root_7_8_1_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.l.l T5_1.l.r suffix3148 = some suffix3149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.l.l T5_1.l.r ([3941579779087450118] ++ tail) = some tail from by
      intro tail
      rfl) suffix3149
  | decide +kernel

theorem ok_root_7_8_1_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.l.r T5_1.l.l suffix3149 = some suffix3150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.l.r T5_1.l.l ([3206930218814562662] ++ tail) = some tail from by
      intro tail
      rfl) suffix3150
  | decide +kernel

theorem ok_root_7_8_1_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.l.r T5_1.l.r suffix3150 = some suffix3151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.l.r T5_1.l.r ([3459281623477215238] ++ tail) = some tail from by
      intro tail
      rfl) suffix3151
  | decide +kernel

theorem ok_root_7_8_1_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.l.l T5_1.l.l suffix3151 = some suffix3184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.l.l T5_1.l.l ([0, 871, 871, 507, 507, 871, 871, 507, 507, 871, 871, 507, 507, 871, 507, 507, 507, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 523, 523, 871, 871, 523, 523] ++ tail) = some tail from by
      intro tail
      rfl) suffix3184
  | decide +kernel

theorem ok_root_7_8_1_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.l.l T5_1.l.r suffix3184 = some suffix3217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.l.l T5_1.l.r ([0, 871, 1255, 507, 963, 871, 1255, 507, 507, 871, 1255, 507, 507, 507, 1255, 507, 507, 871, 1255, 871, 963, 871, 1255, 871, 871, 871, 1255, 523, 963, 871, 1255, 871, 871] ++ tail) = some tail from by
      intro tail
      rfl) suffix3217
  | decide +kernel

theorem ok_root_7_8_1_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.l.r T5_1.l.l suffix3217 = some suffix3250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.l.r T5_1.l.l ([0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 523, 523, 523, 523, 871, 871, 871, 871, 523, 523, 523, 523, 523, 507, 523, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix3250
  | decide +kernel

theorem ok_root_7_8_1_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.l.r T5_1.l.r suffix3250 = some suffix3283 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.l.r T5_1.l.r ([0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 871, 963, 871, 963, 871, 871, 507, 871, 523, 523, 507, 523, 507, 507, 507, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix3283
  | decide +kernel

theorem ok_root_7_8_1_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.l.l T5_1.l.l suffix3283 = some suffix3284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.l.l T5_1.l.l ([3689518705607049494] ++ tail) = some tail from by
      intro tail
      rfl) suffix3284
  | decide +kernel

theorem ok_root_7_8_1_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.l.l T5_1.l.r suffix3284 = some suffix3285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.l.l T5_1.l.r ([3869843354029842438] ++ tail) = some tail from by
      intro tail
      rfl) suffix3285
  | decide +kernel

theorem ok_root_7_8_1_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.l.r T5_1.l.l suffix3285 = some suffix3286 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.l.r T5_1.l.l ([3108150205844111622] ++ tail) = some tail from by
      intro tail
      rfl) suffix3286
  | decide +kernel

theorem ok_root_7_8_1_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.l.r T5_1.l.r suffix3286 = some suffix3287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.l.r T5_1.l.r ([3342575172826791942] ++ tail) = some tail from by
      intro tail
      rfl) suffix3287
  | decide +kernel

theorem ok_root_7_8_1_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.l.l T5_1.l.l suffix3287 = some suffix3320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.l.l T5_1.l.l ([0, 871, 871, 507, 507, 871, 507, 507, 507, 871, 871, 523, 507, 735, 871, 507, 507, 523, 523, 523, 523, 871, 871, 523, 523, 523, 523, 523, 523, 871, 871, 523, 523] ++ tail) = some tail from by
      intro tail
      rfl) suffix3320
  | decide +kernel

theorem ok_root_7_8_1_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.l.l T5_1.l.r suffix3320 = some suffix3346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.l.l T5_1.l.r ([0, 871, 1255, 507, 507, 507, 1255, 507, 507, 507, 507, 4608872458195284590, 507, 507, 871, 523, 523, 871, 1255, 507, 871, 523, 523, 871, 523, 523] ++ tail) = some tail from by
      intro tail
      rfl) suffix3346
  | decide +kernel

theorem ok_root_7_8_1_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.l.r T5_1.l.l suffix3346 = some suffix3379 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.l.r T5_1.l.l ([0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 523, 523, 523, 507, 523, 507, 507, 507, 523, 523, 523, 523, 523, 507, 523, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix3379
  | decide +kernel

theorem ok_root_7_8_1_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.l.r T5_1.l.r suffix3379 = some suffix3412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.l.r T5_1.l.r ([0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 523, 507, 507, 507, 507, 507, 507, 523, 523, 507, 507, 507, 507, 507, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix3412
  | decide +kernel

theorem ok_root_7_8_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_1.l.v) T1_6.r T2_10.l T3_7.l T4_8.l T5_1.l suffix2897 = some suffix3412 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_10.l T3_7.l T4_8.l T5_1.l suffix2898 = some suffix3412
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3147)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3031)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2902)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2900)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2899)
            · exact ok_root_7_8_1_b16_b0
            · exact ok_root_7_8_1_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2901)
            · exact ok_root_7_8_1_b16_b2
            · exact ok_root_7_8_1_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2965)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2935)
            · exact ok_root_7_8_1_b16_b4
            · exact ok_root_7_8_1_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2998)
            · exact ok_root_7_8_1_b16_b6
            · exact ok_root_7_8_1_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3035)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3033)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3032)
            · exact ok_root_7_8_1_b16_b8
            · exact ok_root_7_8_1_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3034)
            · exact ok_root_7_8_1_b16_b10
            · exact ok_root_7_8_1_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3084)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3067)
            · exact ok_root_7_8_1_b16_b12
            · exact ok_root_7_8_1_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3117)
            · exact ok_root_7_8_1_b16_b14
            · exact ok_root_7_8_1_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3283)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3151)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3149)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3148)
            · exact ok_root_7_8_1_b16_b16
            · exact ok_root_7_8_1_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3150)
            · exact ok_root_7_8_1_b16_b18
            · exact ok_root_7_8_1_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3217)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3184)
            · exact ok_root_7_8_1_b16_b20
            · exact ok_root_7_8_1_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3250)
            · exact ok_root_7_8_1_b16_b22
            · exact ok_root_7_8_1_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3287)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3285)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3284)
            · exact ok_root_7_8_1_b16_b24
            · exact ok_root_7_8_1_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3286)
            · exact ok_root_7_8_1_b16_b26
            · exact ok_root_7_8_1_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3346)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3320)
            · exact ok_root_7_8_1_b16_b28
            · exact ok_root_7_8_1_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3379)
            · exact ok_root_7_8_1_b16_b30
            · exact ok_root_7_8_1_b16_b31

theorem ok_root_7_8_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_1.r.v) T1_6.r T2_10.l T3_7.l T4_8.l T5_1.r suffix3412 = some suffix3532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_1.r.v) T1_6.r T2_10.l T3_7.l T4_8.l T5_1.r ([0, 1, 1, 3741157378198470662, 0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 1255, 507, 963, 507, 507, 507, 507, 507, 507, 1, 1, 0, 507, 507, 507, 507, 507, 507, 507, 507, 3905889906133319686, 3527266815004762118, 0, 1255, 963, 1255, 1255, 1255, 963, 1255, 507, 1255, 963, 1255, 1255, 1255, 1255, 963, 1255, 963, 1255, 4609445517323120646, 0, 963, 963, 963, 963, 507, 963, 507, 963, 507, 963, 507, 963, 507, 963, 507, 507, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 507, 963, 4023696700346974214, 3442001973134385158, 4501262146479140870, 0, 507, 507, 963, 507, 507, 507, 507, 507, 507, 507, 507, 507, 963, 963, 523, 963, 507, 963, 507, 963, 523, 523, 507, 963, 507, 507, 3879845524036280326] ++ tail) = some tail from by
      intro tail
      rfl) suffix3532
  | decide +kernel

theorem ok_root_7_8_1_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.r.l T5_1.l.l suffix3533 = some suffix3534 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.r.l T5_1.l.l ([1891519432668696614] ++ tail) = some tail from by
      intro tail
      rfl) suffix3534
  | decide +kernel

theorem ok_root_7_8_1_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.r.l T5_1.l.r suffix3534 = some suffix3535 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.r.l T5_1.l.r ([2207255268582084614] ++ tail) = some tail from by
      intro tail
      rfl) suffix3535
  | decide +kernel

theorem ok_root_7_8_1_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.r.r T5_1.l.l suffix3535 = some suffix3536 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.r.r T5_1.l.l ([1261015737938153878] ++ tail) = some tail from by
      intro tail
      rfl) suffix3536
  | decide +kernel

theorem ok_root_7_8_1_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.r.r T5_1.l.r suffix3536 = some suffix3536 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.r.r T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3536
  | decide +kernel

theorem ok_root_7_8_1_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.r.l T5_1.l.l suffix3536 = some suffix3569 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.r.l T5_1.l.l ([0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 1085375653093265702, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix3569
  | decide +kernel

theorem ok_root_7_8_1_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.r.l T5_1.l.r suffix3569 = some suffix3600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.r.l T5_1.l.r ([0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix3600
  | decide +kernel

theorem ok_root_7_8_1_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.r.r T5_1.l.l suffix3600 = some suffix3601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.r.r T5_1.l.l ([212240266038342582] ++ tail) = some tail from by
      intro tail
      rfl) suffix3601
  | decide +kernel

theorem ok_root_7_8_1_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.r.r T5_1.l.r suffix3601 = some suffix3602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.r.r T5_1.l.r ([284509429762617982] ++ tail) = some tail from by
      intro tail
      rfl) suffix3602
  | decide +kernel

theorem ok_root_7_8_1_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.r.l T5_1.l.l suffix3602 = some suffix3603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.r.l T5_1.l.l ([1648729784638074886] ++ tail) = some tail from by
      intro tail
      rfl) suffix3603
  | decide +kernel

theorem ok_root_7_8_1_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.r.l T5_1.l.r suffix3603 = some suffix3604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.r.l T5_1.l.r ([2045477590041337862] ++ tail) = some tail from by
      intro tail
      rfl) suffix3604
  | decide +kernel

theorem ok_root_7_8_1_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.r.r T5_1.l.l suffix3604 = some suffix3605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.r.r T5_1.l.l ([698066179897380902] ++ tail) = some tail from by
      intro tail
      rfl) suffix3605
  | decide +kernel

theorem ok_root_7_8_1_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.r.r T5_1.l.r suffix3605 = some suffix3605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.r.r T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3605
  | decide +kernel

theorem ok_root_7_8_1_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.r.l T5_1.l.l suffix3605 = some suffix3638 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.r.l T5_1.l.l ([0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix3638
  | decide +kernel

theorem ok_root_7_8_1_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.r.l T5_1.l.r suffix3638 = some suffix3666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.r.l T5_1.l.r ([0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix3666
  | decide +kernel

theorem ok_root_7_8_1_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.r.r T5_1.l.l suffix3666 = some suffix3667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.r.r T5_1.l.l ([5549715017733110] ++ tail) = some tail from by
      intro tail
      rfl) suffix3667
  | decide +kernel

theorem ok_root_7_8_1_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.r.r T5_1.l.r suffix3667 = some suffix3668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.r.r T5_1.l.r ([5660189881348734] ++ tail) = some tail from by
      intro tail
      rfl) suffix3668
  | decide +kernel

theorem ok_root_7_8_1_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.r.l T5_1.l.l suffix3668 = some suffix3669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.r.l T5_1.l.l ([2567058887105536454] ++ tail) = some tail from by
      intro tail
      rfl) suffix3669
  | decide +kernel

theorem ok_root_7_8_1_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.r.l T5_1.l.r suffix3669 = some suffix3670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.r.l T5_1.l.r ([2846326353696751622] ++ tail) = some tail from by
      intro tail
      rfl) suffix3670
  | decide +kernel

theorem ok_root_7_8_1_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.r.r T5_1.l.l suffix3670 = some suffix3671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.r.r T5_1.l.l ([1990598417968214758] ++ tail) = some tail from by
      intro tail
      rfl) suffix3671
  | decide +kernel

theorem ok_root_7_8_1_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.r.r T5_1.l.r suffix3671 = some suffix3672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.r.r T5_1.l.r ([2170742677924122998] ++ tail) = some tail from by
      intro tail
      rfl) suffix3672
  | decide +kernel

theorem ok_root_7_8_1_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.r.l T5_1.l.l suffix3672 = some suffix3705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.r.l T5_1.l.l ([0, 871, 507, 1666339609987363222, 1693361310839206150, 507, 507, 871, 507, 507, 507, 1531231732885811494, 507, 507, 507, 507, 507, 871, 871, 135, 135, 871, 871, 135, 135, 523, 523, 135, 135, 523, 507, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix3705
  | decide +kernel

theorem ok_root_7_8_1_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.r.l T5_1.l.r suffix3705 = some suffix3738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.r.l T5_1.l.r ([0, 507, 507, 963, 963, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 871, 963, 135, 963, 871, 963, 135, 963, 523, 523, 523, 963, 507, 507, 135, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix3738
  | decide +kernel

theorem ok_root_7_8_1_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.r.r T5_1.l.l suffix3738 = some suffix3769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.r.r T5_1.l.l ([0, 135, 135, 135, 135, 135, 135, 1067361245960278374, 1058354175554597086, 698066282557108622, 644023233032450310, 221150983147746054, 212223077461783230, 68213347912250262, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix3769
  | decide +kernel

theorem ok_root_7_8_1_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.r.r T5_1.l.r suffix3769 = some suffix3799 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.r.r T5_1.l.r ([0, 963, 963, 311293541806502534, 963, 135, 95463875645797174, 963, 963, 626052918025384094, 507, 507, 32387041152987982, 963, 135, 135, 135, 135, 135, 135, 135, 135, 135, 963, 135, 135, 135, 135, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix3799
  | decide +kernel

theorem ok_root_7_8_1_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.r.l T5_1.l.l suffix3799 = some suffix3800 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.r.l T5_1.l.l ([2378145369141657870] ++ tail) = some tail from by
      intro tail
      rfl) suffix3800
  | decide +kernel

theorem ok_root_7_8_1_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.r.l T5_1.l.r suffix3800 = some suffix3801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.r.l T5_1.l.r ([2675629475452542982] ++ tail) = some tail from by
      intro tail
      rfl) suffix3801
  | decide +kernel

theorem ok_root_7_8_1_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.r.r T5_1.l.l suffix3801 = some suffix3802 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.r.r T5_1.l.l ([1648325129982505406] ++ tail) = some tail from by
      intro tail
      rfl) suffix3802
  | decide +kernel

theorem ok_root_7_8_1_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.r.r T5_1.l.r suffix3802 = some suffix3803 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.r.r T5_1.l.r ([1900562215584624646] ++ tail) = some tail from by
      intro tail
      rfl) suffix3803
  | decide +kernel

theorem ok_root_7_8_1_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.r.l T5_1.l.l suffix3803 = some suffix3836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.r.l T5_1.l.l ([0, 507, 507, 523, 507, 507, 507, 507, 507, 507, 507, 523, 507, 507, 507, 507, 507, 523, 523, 523, 523, 523, 507, 523, 507, 523, 523, 523, 523, 523, 507, 523, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix3836
  | decide +kernel

theorem ok_root_7_8_1_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.r.l T5_1.l.r suffix3836 = some suffix3869 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.r.l T5_1.l.r ([0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 523, 523, 507, 507, 507, 507, 507, 507, 523, 523, 507, 507, 507, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix3869
  | decide +kernel

theorem ok_root_7_8_1_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.r.r T5_1.l.l suffix3869 = some suffix3902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.r.r T5_1.l.l ([0, 833174237169398006, 851188755937988702, 472956807329870174, 491032855741198598, 68178189444182806, 507, 5356458468111318, 5435700505670574, 553951257891401846, 644084891759071238, 320019180801749366, 356092044134838550, 735, 507, 5567504461943850, 5611570734126070, 1187, 135, 135, 135, 135, 135, 135, 135, 523, 523, 842181410662658366, 851188738758062246, 523, 523, 1187, 32184714185929422] ++ tail) = some tail from by
      intro tail
      rfl) suffix3902
  | decide +kernel

theorem ok_root_7_8_1_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.r.r T5_1.l.r suffix3902 = some suffix3933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.r.r T5_1.l.r ([0, 963, 963, 518116103415656614, 507, 507, 5506155048530814, 963, 824395950955728902, 963, 392156102801748142, 507, 507, 5651247574913974, 963, 523, 963, 135, 963, 135, 507, 135, 135, 523, 523, 869203266108198918, 963, 507, 507, 50260805513376366, 963] ++ tail) = some tail from by
      intro tail
      rfl) suffix3933
  | decide +kernel

theorem ok_root_7_8_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_7.l.v).add T4_8.r.v).add T5_1.l.v) T1_6.r T2_10.l T3_7.l T4_8.r T5_1.l suffix3532 = some suffix3933 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_10.l T3_7.l T4_8.r T5_1.l suffix3533 = some suffix3933
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3668)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3602)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3536)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3535)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3534)
            · exact ok_root_7_8_1_b18_b0
            · exact ok_root_7_8_1_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3536)
            · exact ok_root_7_8_1_b18_b2
            · exact ok_root_7_8_1_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3600)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3569)
            · exact ok_root_7_8_1_b18_b4
            · exact ok_root_7_8_1_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3601)
            · exact ok_root_7_8_1_b18_b6
            · exact ok_root_7_8_1_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3605)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3604)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3603)
            · exact ok_root_7_8_1_b18_b8
            · exact ok_root_7_8_1_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3605)
            · exact ok_root_7_8_1_b18_b10
            · exact ok_root_7_8_1_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3666)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3638)
            · exact ok_root_7_8_1_b18_b12
            · exact ok_root_7_8_1_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3667)
            · exact ok_root_7_8_1_b18_b14
            · exact ok_root_7_8_1_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3799)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3672)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3670)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3669)
            · exact ok_root_7_8_1_b18_b16
            · exact ok_root_7_8_1_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3671)
            · exact ok_root_7_8_1_b18_b18
            · exact ok_root_7_8_1_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3738)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3705)
            · exact ok_root_7_8_1_b18_b20
            · exact ok_root_7_8_1_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3769)
            · exact ok_root_7_8_1_b18_b22
            · exact ok_root_7_8_1_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3803)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3800)
            · exact ok_root_7_8_1_b18_b24
            · exact ok_root_7_8_1_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3802)
            · exact ok_root_7_8_1_b18_b26
            · exact ok_root_7_8_1_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3869)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3836)
            · exact ok_root_7_8_1_b18_b28
            · exact ok_root_7_8_1_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3902)
            · exact ok_root_7_8_1_b18_b30
            · exact ok_root_7_8_1_b18_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_10
