import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_01.Part012

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_10_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.r.v).add T5_3.l.v) T1_2.l T2_1.l T3_9.r T4_10.r T5_3.l suffix14104 = some suffix14104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.r.v).add T5_3.l.v) T1_2.l T2_1.l T3_9.r T4_10.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14104
  | decide +kernel

theorem ok_root_9_10_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.r.v).add T5_3.r.v) T1_2.l T2_1.l T3_9.r T4_10.r T5_3.r suffix14104 = some suffix14104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.r.v).add T5_3.r.v) T1_2.l T2_1.l T3_9.r T4_10.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14104
  | decide +kernel

theorem ok_root_9_10_3_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.l T3_9.l.l T4_10.l.l T5_3.l.l suffix14105 = some suffix14106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.l T3_9.l.l T4_10.l.l T5_3.l.l ([2946167803081387382] ++ tail) = some tail from by
      intro tail
      rfl) suffix14106
  | decide +kernel

theorem ok_root_9_10_3_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.l T3_9.l.l T4_10.l.l T5_3.l.r suffix14106 = some suffix14107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.l T3_9.l.l T4_10.l.l T5_3.l.r ([4300995823761792158] ++ tail) = some tail from by
      intro tail
      rfl) suffix14107
  | decide +kernel

theorem ok_root_9_10_3_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.l T3_9.l.l T4_10.l.r T5_3.l.l suffix14107 = some suffix14108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.l T3_9.l.l T4_10.l.r T5_3.l.l ([2422942002331635334] ++ tail) = some tail from by
      intro tail
      rfl) suffix14108
  | decide +kernel

theorem ok_root_9_10_3_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.l T3_9.l.l T4_10.l.r T5_3.l.r suffix14108 = some suffix14109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.l T3_9.l.l T4_10.l.r T5_3.l.r ([3089475618858695894] ++ tail) = some tail from by
      intro tail
      rfl) suffix14109
  | decide +kernel

theorem ok_root_9_10_3_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.l T3_9.l.r T4_10.l.l T5_3.l.l suffix14109 = some suffix14110 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.l T3_9.l.r T4_10.l.l T5_3.l.l ([3010137388998028478] ++ tail) = some tail from by
      intro tail
      rfl) suffix14110
  | decide +kernel

theorem ok_root_9_10_3_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.l T3_9.l.r T4_10.l.l T5_3.l.r suffix14110 = some suffix14111 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.l T3_9.l.r T4_10.l.l T5_3.l.r ([4248144266246757510] ++ tail) = some tail from by
      intro tail
      rfl) suffix14111
  | decide +kernel

theorem ok_root_9_10_3_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.l T3_9.l.r T4_10.l.r T5_3.l.l suffix14111 = some suffix14111 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.l T3_9.l.r T4_10.l.r T5_3.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14111
  | decide +kernel

theorem ok_root_9_10_3_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.l T3_9.l.r T4_10.l.r T5_3.l.r suffix14111 = some suffix14111 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.l T3_9.l.r T4_10.l.r T5_3.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14111
  | decide +kernel

theorem ok_root_9_10_3_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.r T3_9.l.l T4_10.l.l T5_3.l.l suffix14111 = some suffix14112 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.r T3_9.l.l T4_10.l.l T5_3.l.l ([2271599826785864402] ++ tail) = some tail from by
      intro tail
      rfl) suffix14112
  | decide +kernel

theorem ok_root_9_10_3_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.r T3_9.l.l T4_10.l.l T5_3.l.r suffix14112 = some suffix14113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.r T3_9.l.l T4_10.l.l T5_3.l.r ([3090665621338090114] ++ tail) = some tail from by
      intro tail
      rfl) suffix14113
  | decide +kernel

theorem ok_root_9_10_3_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.r T3_9.l.l T4_10.l.r T5_3.l.l suffix14113 = some suffix14114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.r T3_9.l.l T4_10.l.r T5_3.l.l ([1874064801507266038] ++ tail) = some tail from by
      intro tail
      rfl) suffix14114
  | decide +kernel

theorem ok_root_9_10_3_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.r T3_9.l.l T4_10.l.r T5_3.l.r suffix14114 = some suffix14115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.r T3_9.l.l T4_10.l.r T5_3.l.r ([2621240908936023278] ++ tail) = some tail from by
      intro tail
      rfl) suffix14115
  | decide +kernel

theorem ok_root_9_10_3_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.r T3_9.l.r T4_10.l.l T5_3.l.l suffix14115 = some suffix14115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.r T3_9.l.r T4_10.l.l T5_3.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14115
  | decide +kernel

theorem ok_root_9_10_3_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.r T3_9.l.r T4_10.l.l T5_3.l.r suffix14115 = some suffix14116 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.r T3_9.l.r T4_10.l.l T5_3.l.r ([3136458081049455242] ++ tail) = some tail from by
      intro tail
      rfl) suffix14116
  | decide +kernel

theorem ok_root_9_10_3_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.r T3_9.l.r T4_10.l.r T5_3.l.l suffix14116 = some suffix14116 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.r T3_9.l.r T4_10.l.r T5_3.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14116
  | decide +kernel

theorem ok_root_9_10_3_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.r T3_9.l.r T4_10.l.r T5_3.l.r suffix14116 = some suffix14116 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.r T3_9.l.r T4_10.l.r T5_3.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14116
  | decide +kernel

theorem ok_root_9_10_3_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.l T3_9.l.l T4_10.l.l T5_3.l.l suffix14116 = some suffix14149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.l T3_9.l.l T4_10.l.l T5_3.l.l ([0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix14149
  | decide +kernel

theorem ok_root_9_10_3_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.l T3_9.l.l T4_10.l.l T5_3.l.r suffix14149 = some suffix14182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.l T3_9.l.l T4_10.l.l T5_3.l.r ([0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix14182
  | decide +kernel

theorem ok_root_9_10_3_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.l T3_9.l.l T4_10.l.r T5_3.l.l suffix14182 = some suffix14213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.l T3_9.l.l T4_10.l.r T5_3.l.l ([0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix14213
  | decide +kernel

theorem ok_root_9_10_3_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.l T3_9.l.l T4_10.l.r T5_3.l.r suffix14213 = some suffix14246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.l T3_9.l.l T4_10.l.r T5_3.l.r ([0, 11, 11, 11, 2972382990191623278, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix14246
  | decide +kernel

theorem ok_root_9_10_3_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.l T3_9.l.r T4_10.l.l T5_3.l.l suffix14246 = some suffix14262 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.l T3_9.l.r T4_10.l.l T5_3.l.l ([0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix14262
  | decide +kernel

theorem ok_root_9_10_3_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.l T3_9.l.r T4_10.l.l T5_3.l.r suffix14262 = some suffix14285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.l T3_9.l.r T4_10.l.l T5_3.l.r ([0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix14285
  | decide +kernel

theorem ok_root_9_10_3_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.l T3_9.l.r T4_10.l.r T5_3.l.l suffix14285 = some suffix14295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.l T3_9.l.r T4_10.l.r T5_3.l.l ([0, 11, 11, 11, 11, 11, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix14295
  | decide +kernel

theorem ok_root_9_10_3_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.l T3_9.l.r T4_10.l.r T5_3.l.r suffix14295 = some suffix14313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.l T3_9.l.r T4_10.l.r T5_3.l.r ([0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix14313
  | decide +kernel

theorem ok_root_9_10_3_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.r T3_9.l.l T4_10.l.l T5_3.l.l suffix14313 = some suffix14338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.r T3_9.l.l T4_10.l.l T5_3.l.l ([0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix14338
  | decide +kernel

theorem ok_root_9_10_3_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.r T3_9.l.l T4_10.l.l T5_3.l.r suffix14338 = some suffix14371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.r T3_9.l.l T4_10.l.l T5_3.l.r ([0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix14371
  | decide +kernel

theorem ok_root_9_10_3_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.r T3_9.l.l T4_10.l.r T5_3.l.l suffix14371 = some suffix14398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.r T3_9.l.l T4_10.l.r T5_3.l.l ([0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix14398
  | decide +kernel

theorem ok_root_9_10_3_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.r T3_9.l.l T4_10.l.r T5_3.l.r suffix14398 = some suffix14431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.r T3_9.l.l T4_10.l.r T5_3.l.r ([0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 951, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix14431
  | decide +kernel

theorem ok_root_9_10_3_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.r T3_9.l.r T4_10.l.l T5_3.l.l suffix14431 = some suffix14438 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.r T3_9.l.r T4_10.l.l T5_3.l.l ([0, 11, 11, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix14438
  | decide +kernel

theorem ok_root_9_10_3_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.r T3_9.l.r T4_10.l.l T5_3.l.r suffix14438 = some suffix14460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.r T3_9.l.r T4_10.l.l T5_3.l.r ([0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix14460
  | decide +kernel

theorem ok_root_9_10_3_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.r T3_9.l.r T4_10.l.r T5_3.l.l suffix14460 = some suffix14461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.r T3_9.l.r T4_10.l.r T5_3.l.l ([1794174285836135686] ++ tail) = some tail from by
      intro tail
      rfl) suffix14461
  | decide +kernel

theorem ok_root_9_10_3_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.r T3_9.l.r T4_10.l.r T5_3.l.r suffix14461 = some suffix14483 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.r T3_9.l.r T4_10.l.r T5_3.l.r ([0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix14483
  | decide +kernel

theorem ok_root_9_10_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.l.v).add T4_10.l.v).add T5_3.l.v) T1_2.l T2_1.r T3_9.l T4_10.l T5_3.l suffix14104 = some suffix14483 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.l T2_1.r T3_9.l T4_10.l T5_3.l suffix14105 = some suffix14483
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14116)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14111)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14109)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14107)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14106)
            · exact ok_root_9_10_3_b8_b0
            · exact ok_root_9_10_3_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14108)
            · exact ok_root_9_10_3_b8_b2
            · exact ok_root_9_10_3_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14111)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14110)
            · exact ok_root_9_10_3_b8_b4
            · exact ok_root_9_10_3_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14111)
            · exact ok_root_9_10_3_b8_b6
            · exact ok_root_9_10_3_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14115)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14113)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14112)
            · exact ok_root_9_10_3_b8_b8
            · exact ok_root_9_10_3_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14114)
            · exact ok_root_9_10_3_b8_b10
            · exact ok_root_9_10_3_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14116)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14115)
            · exact ok_root_9_10_3_b8_b12
            · exact ok_root_9_10_3_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14116)
            · exact ok_root_9_10_3_b8_b14
            · exact ok_root_9_10_3_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14313)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14246)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14182)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14149)
            · exact ok_root_9_10_3_b8_b16
            · exact ok_root_9_10_3_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14213)
            · exact ok_root_9_10_3_b8_b18
            · exact ok_root_9_10_3_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14285)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14262)
            · exact ok_root_9_10_3_b8_b20
            · exact ok_root_9_10_3_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14295)
            · exact ok_root_9_10_3_b8_b22
            · exact ok_root_9_10_3_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14431)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14371)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14338)
            · exact ok_root_9_10_3_b8_b24
            · exact ok_root_9_10_3_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14398)
            · exact ok_root_9_10_3_b8_b26
            · exact ok_root_9_10_3_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14460)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14438)
            · exact ok_root_9_10_3_b8_b28
            · exact ok_root_9_10_3_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14461)
            · exact ok_root_9_10_3_b8_b30
            · exact ok_root_9_10_3_b8_b31

theorem ok_root_9_10_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.l.v).add T4_10.l.v).add T5_3.r.v) T1_2.l T2_1.r T3_9.l T4_10.l T5_3.r suffix14483 = some suffix14625 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.l.v).add T4_10.l.v).add T5_3.r.v) T1_2.l T2_1.r T3_9.l T4_10.l T5_3.r ([0, 4175643942492051890, 3661433398506945482, 3987279844827208146, 4139560922367416594, 4607997822355175306, 3314655317120121762, 3877605888898587258, 4608704314528102946, 3760907057839185030, 0, 11, 11, 3662322691873970658, 11, 11, 11, 3932850831916800170, 11, 3689097883304335938, 11, 21, 11, 3680354540927851002, 11, 21, 11, 3797751815156537586, 11, 21, 11, 5, 11, 4140491553745409818, 11, 951, 11, 11, 11, 11, 4176440666798167834, 3742964702146206386, 3815488669205141826, 4059733606170368162, 3969697115772295138, 3635594986164066962, 5, 0, 11, 4148851772758169682, 11, 951, 11, 4104154365718173770, 11, 3725091204111538810, 11, 951, 11, 951, 11, 4608530028404274994, 11, 3814555562750827370, 11, 951, 11, 951, 11, 11, 11, 11, 11, 951, 11, 951, 11, 11, 11, 11, 4608723946093892866, 0, 11, 951, 951, 951, 11, 3472282737849670678, 11, 951, 951, 951, 951, 11, 951, 951, 951, 11, 951, 11, 951, 11, 11, 11, 951, 11, 951, 951, 951, 11, 11, 11, 951, 4094130832334133498, 0, 11, 4077431783384160314, 11, 11, 11, 4609031388128106338, 11, 3869161673503808234, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 4447174686484207274, 3703591002641013806, 3905863440048068946] ++ tail) = some tail from by
      intro tail
      rfl) suffix14625
  | decide +kernel

theorem ok_root_9_10_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.l.v).add T4_10.r.v).add T5_3.l.v) T1_2.l T2_1.r T3_9.l T4_10.r T5_3.l suffix14625 = some suffix14633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.l.v).add T4_10.r.v).add T5_3.l.v) T1_2.l T2_1.r T3_9.l T4_10.r T5_3.l ([0, 1855489200549916414, 2621101764124802382, 1981765551299850238, 2864295998166285958, 1058403791376158718, 2053647421239070142, 2260821297998319422] ++ tail) = some tail from by
      intro tail
      rfl) suffix14633
  | decide +kernel

theorem ok_root_9_10_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.l.v).add T4_10.r.v).add T5_3.r.v) T1_2.l T2_1.r T3_9.l T4_10.r T5_3.r suffix14633 = some suffix14640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.l.v).add T4_10.r.v).add T5_3.r.v) T1_2.l T2_1.r T3_9.l T4_10.r T5_3.r ([0, 3224584577997929534, 3351133890864487478, 2783231170589998142, 3359692360895617842, 3143518926290640230, 3553830835364830042] ++ tail) = some tail from by
      intro tail
      rfl) suffix14640
  | decide +kernel

theorem ok_root_9_10_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_10.l.v).add T5_3.l.v) T1_2.l T2_1.r T3_9.r T4_10.l T5_3.l suffix14640 = some suffix14645 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_10.l.v).add T5_3.l.v) T1_2.l T2_1.r T3_9.r T4_10.l T5_3.l ([0, 4087492881504279338, 3460296763603164422, 3236522434535926290, 2992184563483086190] ++ tail) = some tail from by
      intro tail
      rfl) suffix14645
  | decide +kernel

theorem ok_root_9_10_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_10.l.v).add T5_3.r.v) T1_2.l T2_1.r T3_9.r T4_10.l T5_3.r suffix14645 = some suffix14651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_10.l.v).add T5_3.r.v) T1_2.l T2_1.r T3_9.r T4_10.l T5_3.r ([0, 3898017298283239698, 4519978578275735802, 4186388008557090754, 3798189486219729762, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix14651
  | decide +kernel

theorem ok_root_9_10_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_10.r.v).add T5_3.l.v) T1_2.l T2_1.r T3_9.r T4_10.r T5_3.l suffix14651 = some suffix14652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_10.r.v).add T5_3.l.v) T1_2.l T2_1.r T3_9.r T4_10.r T5_3.l ([3073214284247990270] ++ tail) = some tail from by
      intro tail
      rfl) suffix14652
  | decide +kernel

theorem ok_root_9_10_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_10.r.v).add T5_3.r.v) T1_2.l T2_1.r T3_9.r T4_10.r T5_3.r suffix14652 = some suffix14653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_10.r.v).add T5_3.r.v) T1_2.l T2_1.r T3_9.r T4_10.r T5_3.r ([3298695105942133418] ++ tail) = some tail from by
      intro tail
      rfl) suffix14653
  | decide +kernel

theorem ok_root_9_10_3_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.l T3_9.l.l T4_10.l.l T5_3.l.l suffix14654 = some suffix14672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.l T3_9.l.l T4_10.l.l T5_3.l.l ([0, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix14672
  | decide +kernel

theorem ok_root_9_10_3_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.l T3_9.l.l T4_10.l.l T5_3.l.r suffix14672 = some suffix14673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.l T3_9.l.l T4_10.l.l T5_3.l.r ([3834748507659442314] ++ tail) = some tail from by
      intro tail
      rfl) suffix14673
  | decide +kernel

theorem ok_root_9_10_3_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.l T3_9.l.l T4_10.l.r T5_3.l.l suffix14673 = some suffix14690 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.l T3_9.l.l T4_10.l.r T5_3.l.l ([0, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix14690
  | decide +kernel

theorem ok_root_9_10_3_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.l T3_9.l.l T4_10.l.r T5_3.l.r suffix14690 = some suffix14691 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.l T3_9.l.l T4_10.l.r T5_3.l.r ([3464731956170725954] ++ tail) = some tail from by
      intro tail
      rfl) suffix14691
  | decide +kernel

theorem ok_root_9_10_3_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.l T3_9.l.r T4_10.l.l T5_3.l.l suffix14691 = some suffix14692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.l T3_9.l.r T4_10.l.l T5_3.l.l ([3673392907345206026] ++ tail) = some tail from by
      intro tail
      rfl) suffix14692
  | decide +kernel

theorem ok_root_9_10_3_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.l T3_9.l.r T4_10.l.l T5_3.l.r suffix14692 = some suffix14693 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.l T3_9.l.r T4_10.l.l T5_3.l.r ([3690905826559531282] ++ tail) = some tail from by
      intro tail
      rfl) suffix14693
  | decide +kernel

theorem ok_root_9_10_3_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.l T3_9.l.r T4_10.l.r T5_3.l.l suffix14693 = some suffix14694 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.l T3_9.l.r T4_10.l.r T5_3.l.l ([3118341734984064214] ++ tail) = some tail from by
      intro tail
      rfl) suffix14694
  | decide +kernel

theorem ok_root_9_10_3_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.l T3_9.l.r T4_10.l.r T5_3.l.r suffix14694 = some suffix14695 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.l T3_9.l.r T4_10.l.r T5_3.l.r ([3361509649810463330] ++ tail) = some tail from by
      intro tail
      rfl) suffix14695
  | decide +kernel

theorem ok_root_9_10_3_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.r T3_9.l.l T4_10.l.l T5_3.l.l suffix14695 = some suffix14728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.r T3_9.l.l T4_10.l.l T5_3.l.l ([0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 643, 643, 11, 11, 643, 11, 11, 11, 11, 11, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix14728
  | decide +kernel

theorem ok_root_9_10_3_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.r T3_9.l.l T4_10.l.l T5_3.l.r suffix14728 = some suffix14761 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.r T3_9.l.l T4_10.l.l T5_3.l.r ([0, 11, 643, 11, 643, 11, 11, 11, 643, 11, 11, 11, 11, 11, 11, 11, 11, 643, 643, 643, 643, 11, 643, 643, 643, 11, 11, 11, 11, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix14761
  | decide +kernel

theorem ok_root_9_10_3_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.r T3_9.l.l T4_10.l.r T5_3.l.l suffix14761 = some suffix14794 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.r T3_9.l.l T4_10.l.r T5_3.l.l ([0, 643, 643, 643, 643, 643, 11, 643, 643, 11, 11, 643, 643, 11, 11, 643, 11, 643, 643, 643, 643, 643, 643, 643, 643, 11, 11, 643, 643, 11, 11, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix14794
  | decide +kernel

theorem ok_root_9_10_3_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.r T3_9.l.l T4_10.l.r T5_3.l.r suffix14794 = some suffix14827 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.r T3_9.l.l T4_10.l.r T5_3.l.r ([0, 643, 643, 643, 643, 643, 643, 643, 643, 11, 11, 643, 643, 11, 11, 11, 643, 643, 643, 643, 643, 643, 643, 643, 643, 11, 643, 643, 643, 11, 11, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix14827
  | decide +kernel

theorem ok_root_9_10_3_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.r T3_9.l.r T4_10.l.l T5_3.l.l suffix14827 = some suffix14846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.r T3_9.l.r T4_10.l.l T5_3.l.l ([0, 11, 11, 11, 11, 11, 11, 11, 11, 643, 11, 643, 643, 11, 11, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix14846
  | decide +kernel

theorem ok_root_9_10_3_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.r T3_9.l.r T4_10.l.l T5_3.l.r suffix14846 = some suffix14863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.r T3_9.l.r T4_10.l.l T5_3.l.r ([0, 11, 11, 11, 11, 11, 11, 643, 643, 643, 11, 11, 11, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix14863
  | decide +kernel

theorem ok_root_9_10_3_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.r T3_9.l.r T4_10.l.r T5_3.l.l suffix14863 = some suffix14882 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.r T3_9.l.r T4_10.l.r T5_3.l.l ([0, 643, 643, 643, 11, 11, 11, 11, 643, 643, 643, 643, 11, 11, 643, 643, 643, 11, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix14882
  | decide +kernel

theorem ok_root_9_10_3_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.r T3_9.l.r T4_10.l.r T5_3.l.r suffix14882 = some suffix14904 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.r T3_9.l.r T4_10.l.r T5_3.l.r ([0, 643, 643, 11, 11, 11, 643, 11, 11, 643, 643, 643, 643, 643, 11, 11, 643, 643, 11, 11, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix14904
  | decide +kernel

theorem ok_root_9_10_3_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.l T3_9.l.l T4_10.l.l T5_3.l.l suffix14904 = some suffix14905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.l T3_9.l.l T4_10.l.l T5_3.l.l ([3110680362495404034] ++ tail) = some tail from by
      intro tail
      rfl) suffix14905
  | decide +kernel

theorem ok_root_9_10_3_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.l T3_9.l.l T4_10.l.l T5_3.l.r suffix14905 = some suffix14906 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.l T3_9.l.l T4_10.l.l T5_3.l.r ([4015719925657171658] ++ tail) = some tail from by
      intro tail
      rfl) suffix14906
  | decide +kernel

theorem ok_root_9_10_3_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.l T3_9.l.l T4_10.l.r T5_3.l.l suffix14906 = some suffix14907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.l T3_9.l.l T4_10.l.r T5_3.l.l ([2974948589803330298] ++ tail) = some tail from by
      intro tail
      rfl) suffix14907
  | decide +kernel

theorem ok_root_9_10_3_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.l T3_9.l.l T4_10.l.r T5_3.l.r suffix14907 = some suffix14908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.l T3_9.l.l T4_10.l.r T5_3.l.r ([3528504119323007242] ++ tail) = some tail from by
      intro tail
      rfl) suffix14908
  | decide +kernel

theorem ok_root_9_10_3_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.l T3_9.l.r T4_10.l.l T5_3.l.l suffix14908 = some suffix14909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.l T3_9.l.r T4_10.l.l T5_3.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix14909
  | decide +kernel

theorem ok_root_9_10_3_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.l T3_9.l.r T4_10.l.l T5_3.l.r suffix14909 = some suffix14909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.l T3_9.l.r T4_10.l.l T5_3.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14909
  | decide +kernel

theorem ok_root_9_10_3_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.l T3_9.l.r T4_10.l.r T5_3.l.l suffix14909 = some suffix14910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.l T3_9.l.r T4_10.l.r T5_3.l.l ([2903216116199734122] ++ tail) = some tail from by
      intro tail
      rfl) suffix14910
  | decide +kernel

theorem ok_root_9_10_3_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.l T3_9.l.r T4_10.l.r T5_3.l.r suffix14910 = some suffix14911 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.l T3_9.l.r T4_10.l.r T5_3.l.r ([3389147411355015570] ++ tail) = some tail from by
      intro tail
      rfl) suffix14911
  | decide +kernel

theorem ok_root_9_10_3_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.r T3_9.l.l T4_10.l.l T5_3.l.l suffix14911 = some suffix14941 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.r T3_9.l.l T4_10.l.l T5_3.l.l ([0, 643, 643, 643, 643, 643, 643, 643, 643, 643, 11, 271, 271, 11, 11, 643, 11, 643, 643, 643, 643, 643, 643, 643, 643, 271, 643, 643, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix14941
  | decide +kernel

theorem ok_root_9_10_3_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.r T3_9.l.l T4_10.l.l T5_3.l.r suffix14941 = some suffix14970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.r T3_9.l.l T4_10.l.l T5_3.l.r ([0, 643, 4493171855313720102, 643, 643, 643, 643, 643, 643, 4610621678542901742, 271, 643, 11, 4610665650342507102, 11, 643, 9, 643, 4349047871161733934, 643, 643, 3755473666521293254, 4322786954527387910, 271, 643, 3710411204659077734, 4259710102745625014, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix14970
  | decide +kernel

theorem ok_root_9_10_3_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.r T3_9.l.l T4_10.l.r T5_3.l.l suffix14970 = some suffix15003 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.r T3_9.l.l T4_10.l.r T5_3.l.l ([0, 643, 643, 643, 643, 643, 643, 643, 643, 643, 271, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 271, 643, 643, 643, 643, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix15003
  | decide +kernel

theorem ok_root_9_10_3_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.r T3_9.l.l T4_10.l.r T5_3.l.r suffix15003 = some suffix15036 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.r T3_9.l.l T4_10.l.r T5_3.l.r ([0, 643, 643, 643, 643, 643, 643, 643, 643, 271, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 271, 643, 643, 643, 643, 643, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix15036
  | decide +kernel

theorem ok_root_9_10_3_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.r T3_9.l.r T4_10.l.l T5_3.l.l suffix15036 = some suffix15050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.r T3_9.l.r T4_10.l.l T5_3.l.l ([0, 643, 643, 643, 11, 643, 11, 643, 643, 643, 9, 643, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix15050
  | decide +kernel

theorem ok_root_9_10_3_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.r T3_9.l.r T4_10.l.l T5_3.l.r suffix15050 = some suffix15051 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.r T3_9.l.r T4_10.l.l T5_3.l.r ([3908173901515216610] ++ tail) = some tail from by
      intro tail
      rfl) suffix15051
  | decide +kernel

theorem ok_root_9_10_3_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.r T3_9.l.r T4_10.l.r T5_3.l.l suffix15051 = some suffix15079 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.r T3_9.l.r T4_10.l.r T5_3.l.l ([0, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix15079
  | decide +kernel

theorem ok_root_9_10_3_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.r T3_9.l.r T4_10.l.r T5_3.l.r suffix15079 = some suffix15107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.r T3_9.l.r T4_10.l.r T5_3.l.r ([0, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix15107
  | decide +kernel

theorem ok_root_9_10_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.l.v).add T4_10.l.v).add T5_3.l.v) T1_2.r T2_1.l T3_9.l T4_10.l T5_3.l suffix14653 = some suffix15107 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_1.l T3_9.l T4_10.l T5_3.l suffix14654 = some suffix15107
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14904)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14695)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14691)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14673)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14672)
            · exact ok_root_9_10_3_b16_b0
            · exact ok_root_9_10_3_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14690)
            · exact ok_root_9_10_3_b16_b2
            · exact ok_root_9_10_3_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14693)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14692)
            · exact ok_root_9_10_3_b16_b4
            · exact ok_root_9_10_3_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14694)
            · exact ok_root_9_10_3_b16_b6
            · exact ok_root_9_10_3_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14827)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14761)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14728)
            · exact ok_root_9_10_3_b16_b8
            · exact ok_root_9_10_3_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14794)
            · exact ok_root_9_10_3_b16_b10
            · exact ok_root_9_10_3_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14863)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14846)
            · exact ok_root_9_10_3_b16_b12
            · exact ok_root_9_10_3_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14882)
            · exact ok_root_9_10_3_b16_b14
            · exact ok_root_9_10_3_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14911)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14908)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14906)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14905)
            · exact ok_root_9_10_3_b16_b16
            · exact ok_root_9_10_3_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14907)
            · exact ok_root_9_10_3_b16_b18
            · exact ok_root_9_10_3_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14909)
            · exact ok_root_9_10_3_b16_b20
            · exact ok_root_9_10_3_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14910)
            · exact ok_root_9_10_3_b16_b22
            · exact ok_root_9_10_3_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15036)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14970)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14941)
            · exact ok_root_9_10_3_b16_b24
            · exact ok_root_9_10_3_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15003)
            · exact ok_root_9_10_3_b16_b26
            · exact ok_root_9_10_3_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15051)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15050)
            · exact ok_root_9_10_3_b16_b28
            · exact ok_root_9_10_3_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15079)
            · exact ok_root_9_10_3_b16_b30
            · exact ok_root_9_10_3_b16_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_01
