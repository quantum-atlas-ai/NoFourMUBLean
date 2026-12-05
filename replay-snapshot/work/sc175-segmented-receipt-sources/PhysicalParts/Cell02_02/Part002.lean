import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_02.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_4_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_2.l T2_2.r T3_7.r T4_4.l T5_5.r suffix2838 = some suffix2839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_2.l T2_2.r T3_7.r T4_4.l T5_5.r ([2828266445622080510] ++ tail) = some tail from by
      intro tail
      rfl) suffix2839
  | decide +kernel

theorem ok_root_7_4_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_2.l T2_2.r T3_7.r T4_4.r T5_5.l suffix2839 = some suffix2844 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_2.l T2_2.r T3_7.r T4_4.r T5_5.l ([0, 3253833145311496194, 3325776390274668138, 13, 2966684689398550974] ++ tail) = some tail from by
      intro tail
      rfl) suffix2844
  | decide +kernel

theorem ok_root_7_4_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_2.l T2_2.r T3_7.r T4_4.r T5_5.r suffix2844 = some suffix2845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_2.l T2_2.r T3_7.r T4_4.r T5_5.r ([3019329306543911614] ++ tail) = some tail from by
      intro tail
      rfl) suffix2845
  | decide +kernel

theorem ok_root_7_4_5_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.l.l T5_5.l.l suffix2846 = some suffix2847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.l.l T5_5.l.l ([2900325711357136806] ++ tail) = some tail from by
      intro tail
      rfl) suffix2847
  | decide +kernel

theorem ok_root_7_4_5_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.l.l T5_5.l.r suffix2847 = some suffix2848 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.l.l T5_5.l.r ([2801246639998774846] ++ tail) = some tail from by
      intro tail
      rfl) suffix2848
  | decide +kernel

theorem ok_root_7_4_5_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.l.r T5_5.l.l suffix2848 = some suffix2849 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.l.r T5_5.l.l ([3359692306078175110] ++ tail) = some tail from by
      intro tail
      rfl) suffix2849
  | decide +kernel

theorem ok_root_7_4_5_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.l.r T5_5.l.r suffix2849 = some suffix2850 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.l.r T5_5.l.r ([3179548578924736014] ++ tail) = some tail from by
      intro tail
      rfl) suffix2850
  | decide +kernel

theorem ok_root_7_4_5_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.l.l T5_5.l.l suffix2850 = some suffix2883 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.l.l T5_5.l.l ([0, 343, 47, 343, 47, 343, 343, 343, 47, 343, 343, 343, 47, 343, 343, 343, 343, 343, 47, 47, 47, 343, 47, 343, 47, 343, 47, 343, 47, 343, 343, 343, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix2883
  | decide +kernel

theorem ok_root_7_4_5_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.l.l T5_5.l.r suffix2883 = some suffix2913 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.l.l T5_5.l.r ([0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 343, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix2913
  | decide +kernel

theorem ok_root_7_4_5_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.l.r T5_5.l.l suffix2913 = some suffix2946 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.l.r T5_5.l.l ([0, 863, 47, 863, 47, 343, 47, 863, 47, 343, 47, 863, 47, 343, 47, 343, 343, 47, 47, 863, 47, 863, 47, 863, 47, 343, 47, 863, 47, 343, 47, 863, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix2946
  | decide +kernel

theorem ok_root_7_4_5_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.l.r T5_5.l.r suffix2946 = some suffix2979 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.l.r T5_5.l.r ([0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix2979
  | decide +kernel

theorem ok_root_7_4_5_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.l.l T5_5.l.l suffix2979 = some suffix2980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.l.l T5_5.l.l ([2738195875948933110] ++ tail) = some tail from by
      intro tail
      rfl) suffix2980
  | decide +kernel

theorem ok_root_7_4_5_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.l.l T5_5.l.r suffix2980 = some suffix2981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.l.l T5_5.l.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2981
  | decide +kernel

theorem ok_root_7_4_5_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.l.r T5_5.l.l suffix2981 = some suffix2982 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.l.r T5_5.l.l ([3206569584067325926] ++ tail) = some tail from by
      intro tail
      rfl) suffix2982
  | decide +kernel

theorem ok_root_7_4_5_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.l.r T5_5.l.r suffix2982 = some suffix2983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.l.r T5_5.l.r ([3035433116256218718] ++ tail) = some tail from by
      intro tail
      rfl) suffix2983
  | decide +kernel

theorem ok_root_7_4_5_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.l.l T5_5.l.l suffix2983 = some suffix3015 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.l.l T5_5.l.l ([0, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 47, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343] ++ tail) = some tail from by
      intro tail
      rfl) suffix3015
  | decide +kernel

theorem ok_root_7_4_5_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.l.l T5_5.l.r suffix3015 = some suffix3032 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.l.l T5_5.l.r ([0, 47, 343, 343, 47, 343, 47, 47, 47, 343, 47, 47, 47, 343, 343, 343, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix3032
  | decide +kernel

theorem ok_root_7_4_5_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.l.r T5_5.l.l suffix3032 = some suffix3065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.l.r T5_5.l.l ([0, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 47, 1115, 47, 343, 47, 343, 47, 343, 343, 343, 343, 343, 343, 343, 343] ++ tail) = some tail from by
      intro tail
      rfl) suffix3065
  | decide +kernel

theorem ok_root_7_4_5_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.l.r T5_5.l.r suffix3065 = some suffix3095 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.l.r T5_5.l.r ([0, 47, 47, 47, 47, 47, 47, 47, 343, 343, 343, 343, 343, 343, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix3095
  | decide +kernel

theorem ok_root_7_4_5_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.l.l T5_5.l.l suffix3095 = some suffix3096 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.l.l T5_5.l.l ([2423287632233123838] ++ tail) = some tail from by
      intro tail
      rfl) suffix3096
  | decide +kernel

theorem ok_root_7_4_5_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.l.l T5_5.l.r suffix3096 = some suffix3097 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.l.l T5_5.l.r ([2386916053866098574] ++ tail) = some tail from by
      intro tail
      rfl) suffix3097
  | decide +kernel

theorem ok_root_7_4_5_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.l.r T5_5.l.l suffix3097 = some suffix3098 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.l.r T5_5.l.l ([2891608774120935422] ++ tail) = some tail from by
      intro tail
      rfl) suffix3098
  | decide +kernel

theorem ok_root_7_4_5_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.l.r T5_5.l.r suffix3098 = some suffix3099 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.l.r T5_5.l.r ([2828268396081336134] ++ tail) = some tail from by
      intro tail
      rfl) suffix3099
  | decide +kernel

theorem ok_root_7_4_5_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.l.l T5_5.l.l suffix3099 = some suffix3132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.l.l T5_5.l.l ([0, 1928226217032740862, 47, 47, 47, 863, 47, 863, 47, 1874200562242998270, 47, 2171332257914679294, 47, 343, 47, 343, 47, 1568193634305585150, 47, 543, 47, 1181407649158676158, 47, 863, 47, 1496162377103585278, 47, 1784278128962899966, 47, 1077816061694828294, 1113739305572507342, 1231, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix3132
  | decide +kernel

theorem ok_root_7_4_5_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.l.l T5_5.l.r suffix3132 = some suffix3165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.l.l T5_5.l.r ([0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix3165
  | decide +kernel

theorem ok_root_7_4_5_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.l.r T5_5.l.l suffix3165 = some suffix3198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.l.r T5_5.l.l ([0, 47, 47, 47, 47, 47, 47, 543, 47, 47, 47, 863, 47, 863, 47, 863, 47, 47, 47, 543, 47, 543, 47, 543, 47, 543, 47, 543, 47, 863, 47, 543, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix3198
  | decide +kernel

theorem ok_root_7_4_5_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.l.r T5_5.l.r suffix3198 = some suffix3231 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.l.r T5_5.l.r ([0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix3231
  | decide +kernel

theorem ok_root_7_4_5_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.l.l T5_5.l.l suffix3231 = some suffix3232 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.l.l T5_5.l.l ([2171200136386621438] ++ tail) = some tail from by
      intro tail
      rfl) suffix3232
  | decide +kernel

theorem ok_root_7_4_5_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.l.l T5_5.l.r suffix3232 = some suffix3233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.l.l T5_5.l.r ([2116708666477236222] ++ tail) = some tail from by
      intro tail
      rfl) suffix3233
  | decide +kernel

theorem ok_root_7_4_5_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.l.r T5_5.l.l suffix3233 = some suffix3234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.l.r T5_5.l.l ([2630514010371510270] ++ tail) = some tail from by
      intro tail
      rfl) suffix3234
  | decide +kernel

theorem ok_root_7_4_5_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.l.r T5_5.l.r suffix3234 = some suffix3235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.l.r T5_5.l.r ([2576066546709614526] ++ tail) = some tail from by
      intro tail
      rfl) suffix3235
  | decide +kernel

theorem ok_root_7_4_5_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.l.l T5_5.l.l suffix3235 = some suffix3268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.l.l T5_5.l.l ([0, 343, 343, 343, 47, 343, 343, 343, 47, 343, 343, 343, 343, 343, 343, 343, 343, 1433129523059105790, 1451020827780796414, 1115, 47, 951706476110888790, 343, 1115, 47, 1379103868269371390, 1387996761239408638, 1115, 1115, 843611289028042662, 343, 1115, 343] ++ tail) = some tail from by
      intro tail
      rfl) suffix3268
  | decide +kernel

theorem ok_root_7_4_5_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.l.l T5_5.l.r suffix3268 = some suffix3294 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.l.l T5_5.l.r ([0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 343, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 343, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix3294
  | decide +kernel

theorem ok_root_7_4_5_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.l.r T5_5.l.l suffix3294 = some suffix3327 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.l.r T5_5.l.l ([0, 1115, 47, 995, 47, 343, 47, 863, 47, 343, 343, 1115, 343, 343, 343, 343, 343, 1115, 47, 995, 47, 1115, 47, 995, 47, 1115, 1115, 995, 995, 1115, 343, 995, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix3327
  | decide +kernel

theorem ok_root_7_4_5_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.l.r T5_5.l.r suffix3327 = some suffix3360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.l.r T5_5.l.r ([0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix3360
  | decide +kernel

theorem ok_root_7_4_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_2.r T2_2.l T3_7.l T4_4.l T5_5.l suffix2845 = some suffix3360 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_2.l T3_7.l T4_4.l T5_5.l suffix2846 = some suffix3360
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3095)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2979)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2850)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2848)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2847)
            · exact ok_root_7_4_5_b16_b0
            · exact ok_root_7_4_5_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2849)
            · exact ok_root_7_4_5_b16_b2
            · exact ok_root_7_4_5_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2913)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2883)
            · exact ok_root_7_4_5_b16_b4
            · exact ok_root_7_4_5_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2946)
            · exact ok_root_7_4_5_b16_b6
            · exact ok_root_7_4_5_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2983)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2981)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2980)
            · exact ok_root_7_4_5_b16_b8
            · exact ok_root_7_4_5_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2982)
            · exact ok_root_7_4_5_b16_b10
            · exact ok_root_7_4_5_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3032)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3015)
            · exact ok_root_7_4_5_b16_b12
            · exact ok_root_7_4_5_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3065)
            · exact ok_root_7_4_5_b16_b14
            · exact ok_root_7_4_5_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3231)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3099)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3097)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3096)
            · exact ok_root_7_4_5_b16_b16
            · exact ok_root_7_4_5_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3098)
            · exact ok_root_7_4_5_b16_b18
            · exact ok_root_7_4_5_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3165)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3132)
            · exact ok_root_7_4_5_b16_b20
            · exact ok_root_7_4_5_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3198)
            · exact ok_root_7_4_5_b16_b22
            · exact ok_root_7_4_5_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3235)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3233)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3232)
            · exact ok_root_7_4_5_b16_b24
            · exact ok_root_7_4_5_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3234)
            · exact ok_root_7_4_5_b16_b26
            · exact ok_root_7_4_5_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3294)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3268)
            · exact ok_root_7_4_5_b16_b28
            · exact ok_root_7_4_5_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3327)
            · exact ok_root_7_4_5_b16_b30
            · exact ok_root_7_4_5_b16_b31

theorem ok_root_7_4_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_2.r T2_2.l T3_7.l T4_4.l T5_5.r suffix3360 = some suffix3489 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_2.r T2_2.l T3_7.l T4_4.l T5_5.r ([0, 17, 17, 0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 17, 17, 0, 47, 47, 47, 47, 47, 47, 47, 47, 2332872910053625382, 2720182151271566798, 0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 1801906041246468570, 0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 2341968560163276938, 2476987522604248638, 549447404410706086, 0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 1873505877570071074] ++ tail) = some tail from by
      intro tail
      rfl) suffix3489
  | decide +kernel

theorem ok_root_7_4_5_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.r.l T5_5.l.l suffix3490 = some suffix3491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.r.l T5_5.l.l ([3940655927479185310] ++ tail) = some tail from by
      intro tail
      rfl) suffix3491
  | decide +kernel

theorem ok_root_7_4_5_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.r.l T5_5.l.r suffix3491 = some suffix3492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.r.l T5_5.l.r ([3670440345275928054] ++ tail) = some tail from by
      intro tail
      rfl) suffix3492
  | decide +kernel

theorem ok_root_7_4_5_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.r.r T5_5.l.l suffix3492 = some suffix3493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.r.r T5_5.l.l ([4256241482865032894] ++ tail) = some tail from by
      intro tail
      rfl) suffix3493
  | decide +kernel

theorem ok_root_7_4_5_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.r.r T5_5.l.r suffix3493 = some suffix3493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.r.r T5_5.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3493
  | decide +kernel

theorem ok_root_7_4_5_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.r.l T5_5.l.l suffix3493 = some suffix3526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.r.l T5_5.l.l ([0, 863, 863, 4607363215515287054, 4607266561588059614, 863, 863, 863, 863, 4309950104853913358, 4183849530144882326, 4607380644618419726, 4607266415668239846, 863, 863, 863, 863, 863, 47, 863, 4301039903023103598, 863, 47, 863, 863, 863, 47, 4400127564500836086, 4400022131660463814, 863, 47, 863, 863] ++ tail) = some tail from by
      intro tail
      rfl) suffix3526
  | decide +kernel

theorem ok_root_7_4_5_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.r.l T5_5.l.r suffix3526 = some suffix3557 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.r.l T5_5.l.r ([0, 47, 47, 4598180317788765598, 47, 47, 863, 4589999445269018898, 47, 47, 4580165799120870830, 47, 47, 4544998444422347226, 4562942568693758322, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix3557
  | decide +kernel

theorem ok_root_7_4_5_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.r.r T5_5.l.l suffix3557 = some suffix3558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.r.r T5_5.l.l ([4608128098187664346] ++ tail) = some tail from by
      intro tail
      rfl) suffix3558
  | decide +kernel

theorem ok_root_7_4_5_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.r.r T5_5.l.r suffix3558 = some suffix3559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.r.r T5_5.l.r ([4607882219992422906] ++ tail) = some tail from by
      intro tail
      rfl) suffix3559
  | decide +kernel

theorem ok_root_7_4_5_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.r.l T5_5.l.l suffix3559 = some suffix3560 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.r.l T5_5.l.l ([3814554674433900542] ++ tail) = some tail from by
      intro tail
      rfl) suffix3560
  | decide +kernel

theorem ok_root_7_4_5_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.r.l T5_5.l.r suffix3560 = some suffix3561 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.r.l T5_5.l.r ([3544339186677960270] ++ tail) = some tail from by
      intro tail
      rfl) suffix3561
  | decide +kernel

theorem ok_root_7_4_5_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.r.r T5_5.l.l suffix3561 = some suffix3562 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.r.r T5_5.l.l ([4454152850166513662] ++ tail) = some tail from by
      intro tail
      rfl) suffix3562
  | decide +kernel

theorem ok_root_7_4_5_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.r.r T5_5.l.r suffix3562 = some suffix3562 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.r.r T5_5.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3562
  | decide +kernel

theorem ok_root_7_4_5_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.r.l T5_5.l.l suffix3562 = some suffix3595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.r.l T5_5.l.l ([0, 1115, 4165835002903830182, 4607389277628538382, 4607266261166882294, 1115, 343, 4212053129614195282, 4302006374863977002, 1115, 1115, 1115, 4607257301974187534, 1115, 343, 1115, 1115, 1115, 1115, 1115, 4400021959987633870, 863, 343, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 343, 1115, 1115] ++ tail) = some tail from by
      intro tail
      rfl) suffix3595
  | decide +kernel

theorem ok_root_7_4_5_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.r.l T5_5.l.r suffix3595 = some suffix3623 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.r.l T5_5.l.r ([0, 4057748813802602046, 47, 4562151271879818686, 343, 47, 4400944829131766274, 4526896085058181578, 343, 343, 343, 4274896816236681770, 47, 47, 4291935766599835222, 47, 47, 47, 47, 47, 343, 47, 1115, 4183849418693893622, 47, 47, 1115, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix3623
  | decide +kernel

theorem ok_root_7_4_5_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.r.r T5_5.l.l suffix3623 = some suffix3624 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.r.r T5_5.l.l ([4031997105533156250] ++ tail) = some tail from by
      intro tail
      rfl) suffix3624
  | decide +kernel

theorem ok_root_7_4_5_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.r.r T5_5.l.r suffix3624 = some suffix3625 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.r.r T5_5.l.r ([4310784875725322946] ++ tail) = some tail from by
      intro tail
      rfl) suffix3625
  | decide +kernel

theorem ok_root_7_4_5_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.r.l T5_5.l.l suffix3625 = some suffix3626 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.r.l T5_5.l.l ([3378093680704925574] ++ tail) = some tail from by
      intro tail
      rfl) suffix3626
  | decide +kernel

theorem ok_root_7_4_5_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.r.l T5_5.l.r suffix3626 = some suffix3627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.r.l T5_5.l.r ([3332723785083858670] ++ tail) = some tail from by
      intro tail
      rfl) suffix3627
  | decide +kernel

theorem ok_root_7_4_5_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.r.r T5_5.l.l suffix3627 = some suffix3628 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.r.r T5_5.l.l ([3662136541052735070] ++ tail) = some tail from by
      intro tail
      rfl) suffix3628
  | decide +kernel

theorem ok_root_7_4_5_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.r.r T5_5.l.r suffix3628 = some suffix3629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.r.r T5_5.l.r ([3643849772897340878] ++ tail) = some tail from by
      intro tail
      rfl) suffix3629
  | decide +kernel

theorem ok_root_7_4_5_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.r.l T5_5.l.l suffix3629 = some suffix3662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.r.l T5_5.l.l ([0, 543, 47, 543, 543, 543, 47, 543, 543, 995, 47, 995, 995, 863, 47, 863, 863, 543, 47, 543, 543, 543, 47, 543, 543, 543, 47, 543, 543, 543, 47, 543, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix3662
  | decide +kernel

theorem ok_root_7_4_5_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.r.l T5_5.l.r suffix3662 = some suffix3695 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.r.l T5_5.l.r ([0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix3695
  | decide +kernel

theorem ok_root_7_4_5_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.r.r T5_5.l.l suffix3695 = some suffix3726 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.r.r T5_5.l.l ([0, 4148243035558641230, 4184166339590938150, 863, 863, 4608110557465918290, 4608101813004810922, 995, 995, 995, 4580447291067571718, 995, 4607925865299123066, 4554146380913539890, 4608136817105738418, 543, 543, 995, 543, 543, 543, 4607899785804553398, 543, 543, 543, 995, 995, 543, 543, 995, 995] ++ tail) = some tail from by
      intro tail
      rfl) suffix3726
  | decide +kernel

theorem ok_root_7_4_5_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.r.r T5_5.l.r suffix3726 = some suffix3756 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.r.r T5_5.l.r ([0, 4220089643623235062, 47, 4607873380756830914, 47, 4608101873218271754, 4608110729533143386, 4337068674272296534, 47, 4607389784157740470, 4607873183280650994, 47, 4608119293706312226, 4608110566399908234, 543, 47, 543, 4085096253119380894, 543, 47, 543, 543, 543, 47, 995, 4184078490329898478, 47, 47, 543, 4607855814332201658] ++ tail) = some tail from by
      intro tail
      rfl) suffix3756
  | decide +kernel

theorem ok_root_7_4_5_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.r.l T5_5.l.l suffix3756 = some suffix3757 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.r.l T5_5.l.l ([3188950897680551934] ++ tail) = some tail from by
      intro tail
      rfl) suffix3757
  | decide +kernel

theorem ok_root_7_4_5_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.r.l T5_5.l.r suffix3757 = some suffix3758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.r.l T5_5.l.r ([3143519463734529942] ++ tail) = some tail from by
      intro tail
      rfl) suffix3758
  | decide +kernel

theorem ok_root_7_4_5_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.r.r T5_5.l.l suffix3758 = some suffix3759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.r.r T5_5.l.l ([3787955305903603710] ++ tail) = some tail from by
      intro tail
      rfl) suffix3759
  | decide +kernel

theorem ok_root_7_4_5_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.r.r T5_5.l.r suffix3759 = some suffix3760 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.r.r T5_5.l.r ([3751557450918215542] ++ tail) = some tail from by
      intro tail
      rfl) suffix3760
  | decide +kernel

theorem ok_root_7_4_5_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.r.l T5_5.l.l suffix3760 = some suffix3793 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.r.l T5_5.l.l ([0, 995, 47, 995, 995, 863, 47, 995, 995, 995, 995, 995, 995, 995, 343, 995, 995, 995, 47, 995, 543, 995, 47, 995, 543, 995, 995, 995, 995, 995, 995, 995, 995] ++ tail) = some tail from by
      intro tail
      rfl) suffix3793
  | decide +kernel

theorem ok_root_7_4_5_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.r.l T5_5.l.r suffix3793 = some suffix3826 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.r.l T5_5.l.r ([0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 1115, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix3826
  | decide +kernel

theorem ok_root_7_4_5_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.r.r T5_5.l.l suffix3826 = some suffix3859 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.r.r T5_5.l.l ([0, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995] ++ tail) = some tail from by
      intro tail
      rfl) suffix3859
  | decide +kernel

theorem ok_root_7_4_5_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.r.r T5_5.l.r suffix3859 = some suffix3890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.r.r T5_5.l.r ([0, 4436050868566703782, 47, 4607415983609265566, 4607881773332724506, 47, 4509119181009738258, 4590113605558319530, 995, 4354986049730715174, 4607450979153812870, 1115, 47, 4338096744559188474, 4419082373006367154, 995, 47, 995, 4319054301532610126, 47, 47, 995, 4607864395794340578, 995, 47, 995, 995, 995, 47, 995, 995] ++ tail) = some tail from by
      intro tail
      rfl) suffix3890
  | decide +kernel

theorem ok_root_7_4_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_2.r T2_2.l T3_7.l T4_4.r T5_5.l suffix3489 = some suffix3890 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_2.l T3_7.l T4_4.r T5_5.l suffix3490 = some suffix3890
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3625)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3559)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3493)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3492)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3491)
            · exact ok_root_7_4_5_b18_b0
            · exact ok_root_7_4_5_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3493)
            · exact ok_root_7_4_5_b18_b2
            · exact ok_root_7_4_5_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3557)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3526)
            · exact ok_root_7_4_5_b18_b4
            · exact ok_root_7_4_5_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3558)
            · exact ok_root_7_4_5_b18_b6
            · exact ok_root_7_4_5_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3562)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3561)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3560)
            · exact ok_root_7_4_5_b18_b8
            · exact ok_root_7_4_5_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3562)
            · exact ok_root_7_4_5_b18_b10
            · exact ok_root_7_4_5_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3623)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3595)
            · exact ok_root_7_4_5_b18_b12
            · exact ok_root_7_4_5_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3624)
            · exact ok_root_7_4_5_b18_b14
            · exact ok_root_7_4_5_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3756)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3629)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3627)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3626)
            · exact ok_root_7_4_5_b18_b16
            · exact ok_root_7_4_5_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3628)
            · exact ok_root_7_4_5_b18_b18
            · exact ok_root_7_4_5_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3695)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3662)
            · exact ok_root_7_4_5_b18_b20
            · exact ok_root_7_4_5_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3726)
            · exact ok_root_7_4_5_b18_b22
            · exact ok_root_7_4_5_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3760)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3758)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3757)
            · exact ok_root_7_4_5_b18_b24
            · exact ok_root_7_4_5_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3759)
            · exact ok_root_7_4_5_b18_b26
            · exact ok_root_7_4_5_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3826)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3793)
            · exact ok_root_7_4_5_b18_b28
            · exact ok_root_7_4_5_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3859)
            · exact ok_root_7_4_5_b18_b30
            · exact ok_root_7_4_5_b18_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_02
