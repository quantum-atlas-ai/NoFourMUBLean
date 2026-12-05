import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell00_10.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_8_7_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.l.l T5_7.l.r suffix3816 = some suffix3849 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.l.l T5_7.l.r ([0, 715, 715, 715, 715, 947, 947, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix3849
  | decide +kernel

theorem ok_root_1_8_7_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.l.r T5_7.l.l suffix3849 = some suffix3882 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.l.r T5_7.l.l ([0, 947, 715, 947, 715, 947, 947, 947, 947, 715, 715, 947, 715, 947, 715, 947, 947, 715, 715, 947, 715, 947, 715, 947, 947, 31, 715, 31, 715, 947, 715, 947, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix3882
  | decide +kernel

theorem ok_root_1_8_7_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.l.r T5_7.l.r suffix3882 = some suffix3915 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.l.r T5_7.l.r ([0, 715, 715, 715, 715, 715, 715, 947, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 567, 567, 715, 715, 715, 567, 715, 715, 715, 715, 715, 715, 715, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix3915
  | decide +kernel

theorem ok_root_1_8_7_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.l.l T5_7.l.l suffix3915 = some suffix3943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.l.l T5_7.l.l ([0, 947, 947, 947, 947, 6161205785367866, 947, 947, 947, 947, 947, 947, 6565782493771522, 947, 947, 947, 947, 947, 5809577215750990, 947, 947, 527835751396626438, 947, 947, 947, 5748038865605534, 6258082816062794, 947] ++ tail) = some tail from by
      intro tail
      rfl) suffix3943
  | decide +kernel

theorem ok_root_1_8_7_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.l.l T5_7.l.r suffix3943 = some suffix3970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.l.l T5_7.l.r ([0, 947, 947, 947, 947, 947, 947, 947, 5, 947, 947, 947, 5, 947, 947, 947, 947, 5853411551188090, 947, 947, 947, 5338823374328814, 715, 715, 5, 947, 947] ++ tail) = some tail from by
      intro tail
      rfl) suffix3970
  | decide +kernel

theorem ok_root_1_8_7_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.l.r T5_7.l.l suffix3970 = some suffix4003 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.l.r T5_7.l.l ([0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947] ++ tail) = some tail from by
      intro tail
      rfl) suffix4003
  | decide +kernel

theorem ok_root_1_8_7_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.l.r T5_7.l.r suffix4003 = some suffix4036 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.l.r T5_7.l.r ([0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 715, 715, 715, 715, 947, 947, 947, 947] ++ tail) = some tail from by
      intro tail
      rfl) suffix4036
  | decide +kernel

theorem ok_root_1_8_7_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.l.l T5_7.l.l suffix4036 = some suffix4069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.l.l T5_7.l.l ([0, 1287, 715, 715, 715, 1287, 1287, 947, 715, 1287, 715, 1287, 715, 1287, 1287, 1287, 1287, 31, 715, 31, 715, 1287, 715, 31, 715, 31, 715, 31, 715, 2180470907572809734, 1287, 31, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix4069
  | decide +kernel

theorem ok_root_1_8_7_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.l.l T5_7.l.r suffix4069 = some suffix4095 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.l.l T5_7.l.r ([0, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix4095
  | decide +kernel

theorem ok_root_1_8_7_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.l.r T5_7.l.l suffix4095 = some suffix4128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.l.r T5_7.l.l ([0, 715, 715, 947, 715, 947, 715, 947, 715, 31, 715, 1287, 715, 1287, 715, 1287, 1287, 31, 715, 31, 715, 31, 715, 31, 715, 31, 31, 31, 31, 31, 715, 31, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix4128
  | decide +kernel

theorem ok_root_1_8_7_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.l.r T5_7.l.r suffix4128 = some suffix4161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.l.r T5_7.l.r ([0, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix4161
  | decide +kernel

theorem ok_root_1_8_7_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.l.l T5_7.l.l suffix4161 = some suffix4180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.l.l T5_7.l.l ([0, 1287, 5, 1287, 947, 1287, 1287, 1287, 1287, 482703040999059558, 293481427717059006, 1287, 947, 6222924163429778, 6178857824073266, 5, 1287, 1287, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4180
  | decide +kernel

theorem ok_root_1_8_7_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.l.l T5_7.l.r suffix4180 = some suffix4188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.l.l T5_7.l.r ([0, 947, 5, 5, 715, 715, 5, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix4188
  | decide +kernel

theorem ok_root_1_8_7_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.l.r T5_7.l.l suffix4188 = some suffix4221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.l.r T5_7.l.l ([0, 947, 947, 947, 947, 1287, 1287, 1287, 947, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 947, 947, 947, 947, 1287, 947, 1287, 947, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287] ++ tail) = some tail from by
      intro tail
      rfl) suffix4221
  | decide +kernel

theorem ok_root_1_8_7_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.l.r T5_7.l.r suffix4221 = some suffix4251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.l.r T5_7.l.r ([0, 947, 715, 947, 715, 947, 1287, 947, 947, 1287, 715, 1287, 715, 1287, 1287, 715, 715, 715, 715, 947, 947, 947, 947, 715, 715, 715, 715, 1287, 1287, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix4251
  | decide +kernel

theorem ok_root_1_8_7_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.l.l T5_7.l.l suffix4251 = some suffix4284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.l.l T5_7.l.l ([0, 947, 715, 715, 715, 947, 947, 947, 715, 31, 715, 31, 715, 2333751607431192582, 715, 31, 715, 3509243131262541830, 715, 947, 715, 1, 2261526965061107718, 947, 947, 31, 715, 31, 715, 1, 2261359873703825414, 31, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix4284
  | decide +kernel

theorem ok_root_1_8_7_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.l.l T5_7.l.r suffix4284 = some suffix4317 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.l.l T5_7.l.r ([0, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 2063113572228141062, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix4317
  | decide +kernel

theorem ok_root_1_8_7_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.l.r T5_7.l.l suffix4317 = some suffix4350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.l.r T5_7.l.l ([0, 715, 715, 947, 567, 947, 715, 947, 715, 31, 715, 31, 715, 31, 715, 31, 715, 31, 715, 947, 567, 947, 715, 947, 567, 31, 31, 31, 31, 31, 715, 31, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix4350
  | decide +kernel

theorem ok_root_1_8_7_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.l.r T5_7.l.r suffix4350 = some suffix4383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.l.r T5_7.l.r ([0, 715, 715, 567, 567, 715, 715, 567, 567, 715, 715, 715, 715, 715, 715, 715, 715, 715, 567, 567, 567, 715, 715, 567, 567, 715, 715, 715, 567, 715, 715, 715, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix4383
  | decide +kernel

theorem ok_root_1_8_7_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.l.l T5_7.l.l suffix4383 = some suffix4384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.l.l T5_7.l.l ([798636376889995270] ++ tail) = some tail from by
      intro tail
      rfl) suffix4384
  | decide +kernel

theorem ok_root_1_8_7_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.l.l T5_7.l.r suffix4384 = some suffix4410 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.l.l T5_7.l.r ([0, 947, 221265392591434238, 947, 947, 5479818493653654, 947, 947, 446313501393154302, 275176663904416302, 715, 715, 947, 5914941000906178, 905680508975632390, 554223953627836542, 947, 947, 5611751097676574, 5668796752532506, 869467071354638342, 608135216359272638, 715, 715, 5523824493646678, 5576489307034682] ++ tail) = some tail from by
      intro tail
      rfl) suffix4410
  | decide +kernel

theorem ok_root_1_8_7_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.l.r T5_7.l.l suffix4410 = some suffix4443 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.l.r T5_7.l.l ([0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 6328417099830690, 947, 947, 947, 947, 947, 947, 947, 1, 947, 6398751492674914, 947, 158800263669322190, 947, 947, 947, 1, 5959093231301762, 6363575651800490, 947] ++ tail) = some tail from by
      intro tail
      rfl) suffix4443
  | decide +kernel

theorem ok_root_1_8_7_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.l.r T5_7.l.r suffix4443 = some suffix4476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.l.r T5_7.l.r ([0, 947, 715, 947, 567, 947, 947, 947, 947, 715, 715, 715, 715, 947, 947, 947, 947, 947, 715, 567, 567, 947, 947, 947, 947, 715, 715, 715, 715, 947, 947, 947, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix4476
  | decide +kernel

theorem ok_root_1_8_7_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.l.l T5_7.l.l suffix4476 = some suffix4509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.l.l T5_7.l.l ([0, 31, 715, 31, 31, 31, 715, 31, 715, 31, 715, 31, 31, 31, 715, 31, 31, 31, 715, 31, 31, 31, 715, 31, 31, 31, 31, 31, 31, 31, 2243011301086490630, 31, 31] ++ tail) = some tail from by
      intro tail
      rfl) suffix4509
  | decide +kernel

theorem ok_root_1_8_7_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.l.l T5_7.l.r suffix4509 = some suffix4538 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.l.l T5_7.l.r ([0, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix4538
  | decide +kernel

theorem ok_root_1_8_7_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.l.r T5_7.l.l suffix4538 = some suffix4571 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.l.r T5_7.l.l ([0, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31] ++ tail) = some tail from by
      intro tail
      rfl) suffix4571
  | decide +kernel

theorem ok_root_1_8_7_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.l.r T5_7.l.r suffix4571 = some suffix4604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.l.r T5_7.l.r ([0, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 31, 715, 31, 715, 31, 715, 31, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix4604
  | decide +kernel

theorem ok_root_1_8_7_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.l.l T5_7.l.l suffix4604 = some suffix4605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.l.l T5_7.l.l ([744157920693842046] ++ tail) = some tail from by
      intro tail
      rfl) suffix4605
  | decide +kernel

theorem ok_root_1_8_7_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.l.l T5_7.l.r suffix4605 = some suffix4622 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.l.l T5_7.l.r ([0, 482227966374310214, 715, 715, 715, 5835905021187394, 5, 715, 715, 842252045493678086, 715, 715, 5444702589342598, 5479783815025754, 715, 715, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4622
  | decide +kernel

theorem ok_root_1_8_7_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.l.r T5_7.l.l suffix4622 = some suffix4655 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.l.r T5_7.l.l ([0, 31, 715, 31, 715, 6293249857263074, 1287, 1287, 947, 31, 715, 31, 31, 1287, 1287, 1287, 1287, 31, 715, 31, 31, 5915233016968198, 5906342409417922, 6328408417629682, 6301968624064098, 31, 31, 31, 31, 31, 5862396278871282, 31, 1287] ++ tail) = some tail from by
      intro tail
      rfl) suffix4655
  | decide +kernel

theorem ok_root_1_8_7_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.l.r T5_7.l.r suffix4655 = some suffix4688 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.l.r T5_7.l.r ([0, 715, 715, 715, 715, 947, 715, 947, 715, 715, 715, 715, 715, 1287, 715, 715, 715, 715, 715, 715, 715, 5906265083155802, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix4688
  | decide +kernel

theorem ok_root_1_8_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.l.v) T1_0.r T2_10.l T3_1.r T4_8.l T5_7.l suffix3782 = some suffix4688 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_10.l T3_1.r T4_8.l T5_7.l suffix3783 = some suffix4688
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4251)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4036)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3915)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3849)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3816)
            · exact ok_root_1_8_7_b20_b0
            · exact ok_root_1_8_7_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3882)
            · exact ok_root_1_8_7_b20_b2
            · exact ok_root_1_8_7_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3970)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3943)
            · exact ok_root_1_8_7_b20_b4
            · exact ok_root_1_8_7_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4003)
            · exact ok_root_1_8_7_b20_b6
            · exact ok_root_1_8_7_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4161)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4095)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4069)
            · exact ok_root_1_8_7_b20_b8
            · exact ok_root_1_8_7_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4128)
            · exact ok_root_1_8_7_b20_b10
            · exact ok_root_1_8_7_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4188)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4180)
            · exact ok_root_1_8_7_b20_b12
            · exact ok_root_1_8_7_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4221)
            · exact ok_root_1_8_7_b20_b14
            · exact ok_root_1_8_7_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4476)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4383)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4317)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4284)
            · exact ok_root_1_8_7_b20_b16
            · exact ok_root_1_8_7_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4350)
            · exact ok_root_1_8_7_b20_b18
            · exact ok_root_1_8_7_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4410)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4384)
            · exact ok_root_1_8_7_b20_b20
            · exact ok_root_1_8_7_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4443)
            · exact ok_root_1_8_7_b20_b22
            · exact ok_root_1_8_7_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4604)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4538)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4509)
            · exact ok_root_1_8_7_b20_b24
            · exact ok_root_1_8_7_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4571)
            · exact ok_root_1_8_7_b20_b26
            · exact ok_root_1_8_7_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4622)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4605)
            · exact ok_root_1_8_7_b20_b28
            · exact ok_root_1_8_7_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4655)
            · exact ok_root_1_8_7_b20_b30
            · exact ok_root_1_8_7_b20_b31

theorem ok_root_1_8_7_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.r.l.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.l.l T5_7.r.l suffix4689 = some suffix4708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.r.l.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.l.l T5_7.r.l ([0, 715, 715, 59249103233610978, 947, 715, 715, 715, 715, 715, 500100713280434798, 715, 5685590259054298, 715, 715, 715, 715, 715, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix4708
  | decide +kernel

theorem ok_root_1_8_7_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.r.r.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.l.l T5_7.r.r suffix4708 = some suffix4709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.r.r.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.l.l T5_7.r.r ([5467785039518482] ++ tail) = some tail from by
      intro tail
      rfl) suffix4709
  | decide +kernel

theorem ok_root_1_8_7_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.r.l.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.l.r T5_7.r.l suffix4709 = some suffix4734 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.r.l.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.l.r T5_7.r.l ([0, 715, 715, 715, 947, 715, 715, 715, 715, 715, 715, 567, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix4734
  | decide +kernel

theorem ok_root_1_8_7_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.r.r.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.l.r T5_7.r.r suffix4734 = some suffix4735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.r.r.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.l.r T5_7.r.r ([6493348742536270] ++ tail) = some tail from by
      intro tail
      rfl) suffix4735
  | decide +kernel

theorem ok_root_1_8_7_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.r.l.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.l.l T5_7.r.l suffix4735 = some suffix4736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.r.l.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.l.l T5_7.r.l ([772544098463643278] ++ tail) = some tail from by
      intro tail
      rfl) suffix4736
  | decide +kernel

theorem ok_root_1_8_7_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.r.r.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.l.l T5_7.r.r suffix4736 = some suffix4736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.r.r.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.l.l T5_7.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4736
  | decide +kernel

theorem ok_root_1_8_7_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.r.l.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.l.r T5_7.r.l suffix4736 = some suffix4757 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.r.l.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.l.r T5_7.r.l ([0, 947, 947, 947, 947, 6591904459454706, 947, 947, 21, 947, 947, 947, 947, 21, 715, 715, 715, 715, 947, 947, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix4757
  | decide +kernel

theorem ok_root_1_8_7_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.r.r.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.l.r T5_7.r.r suffix4757 = some suffix4758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.r.r.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.l.r T5_7.r.r ([6494542315567562] ++ tail) = some tail from by
      intro tail
      rfl) suffix4758
  | decide +kernel

theorem ok_root_1_8_7_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.r.l.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.l.l T5_7.r.l suffix4758 = some suffix4759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.r.l.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.l.l T5_7.r.l ([968709695621561010] ++ tail) = some tail from by
      intro tail
      rfl) suffix4759
  | decide +kernel

theorem ok_root_1_8_7_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.r.r.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.l.l T5_7.r.r suffix4759 = some suffix4759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.r.r.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.l.l T5_7.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4759
  | decide +kernel

theorem ok_root_1_8_7_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.r.l.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.l.r T5_7.r.l suffix4759 = some suffix4780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.r.l.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.l.r T5_7.r.l ([0, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix4780
  | decide +kernel

theorem ok_root_1_8_7_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.r.r.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.l.r T5_7.r.r suffix4780 = some suffix4781 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.r.r.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.l.r T5_7.r.r ([6079597354925558] ++ tail) = some tail from by
      intro tail
      rfl) suffix4781
  | decide +kernel

theorem ok_root_1_8_7_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.r.l.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.l.l T5_7.r.l suffix4781 = some suffix4782 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.r.l.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.l.l T5_7.r.l ([1398047591488288634] ++ tail) = some tail from by
      intro tail
      rfl) suffix4782
  | decide +kernel

theorem ok_root_1_8_7_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.r.r.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.l.l T5_7.r.r suffix4782 = some suffix4782 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.r.r.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.l.l T5_7.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4782
  | decide +kernel

theorem ok_root_1_8_7_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.r.l.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.l.r T5_7.r.l suffix4782 = some suffix4797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.r.l.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.l.r T5_7.r.l ([0, 715, 715, 715, 715, 715, 715, 715, 5, 715, 21, 715, 715, 715, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix4797
  | decide +kernel

theorem ok_root_1_8_7_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.r.r.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.l.r T5_7.r.r suffix4797 = some suffix4798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.r.r.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.l.r T5_7.r.r ([6318637576346186] ++ tail) = some tail from by
      intro tail
      rfl) suffix4798
  | decide +kernel

theorem ok_root_1_8_7_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.r.l.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.l.l T5_7.r.l suffix4798 = some suffix4823 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.r.l.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.l.l T5_7.r.l ([0, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 1513217175672344750, 715, 715, 715, 715, 715, 715, 715, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix4823
  | decide +kernel

theorem ok_root_1_8_7_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.r.r.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.l.l T5_7.r.r suffix4823 = some suffix4824 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.r.r.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.l.l T5_7.r.r ([590171228509763618] ++ tail) = some tail from by
      intro tail
      rfl) suffix4824
  | decide +kernel

theorem ok_root_1_8_7_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.r.l.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.l.r T5_7.r.l suffix4824 = some suffix4857 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.r.l.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.l.r T5_7.r.l ([0, 715, 715, 567, 567, 715, 715, 567, 567, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 567, 567, 715, 715, 567, 567, 715, 715, 567, 715, 715, 715, 567, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix4857
  | decide +kernel

theorem ok_root_1_8_7_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.r.r.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.l.r T5_7.r.r suffix4857 = some suffix4858 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.r.r.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.l.r T5_7.r.r ([6131091474890062] ++ tail) = some tail from by
      intro tail
      rfl) suffix4858
  | decide +kernel

theorem ok_root_1_8_7_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.r.l.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.l.l T5_7.r.l suffix4858 = some suffix4859 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.r.l.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.l.l T5_7.r.l ([5637340672005650] ++ tail) = some tail from by
      intro tail
      rfl) suffix4859
  | decide +kernel

theorem ok_root_1_8_7_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.r.r.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.l.l T5_7.r.r suffix4859 = some suffix4860 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.r.r.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.l.l T5_7.r.r ([5667899288655786] ++ tail) = some tail from by
      intro tail
      rfl) suffix4860
  | decide +kernel

theorem ok_root_1_8_7_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.r.l.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.l.r T5_7.r.l suffix4860 = some suffix4893 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.r.l.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.l.r T5_7.r.l ([0, 715, 6169726866110298, 567, 947, 947, 21, 947, 21, 715, 715, 715, 715, 947, 6222580590991250, 715, 21, 715, 5826842765956618, 567, 567, 6055575317714482, 21, 947, 21, 715, 715, 715, 715, 715, 5985206556726946, 715, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix4893
  | decide +kernel

theorem ok_root_1_8_7_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.r.r.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.l.r T5_7.r.r suffix4893 = some suffix4894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.r.r.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.l.r T5_7.r.r ([6178037837388002] ++ tail) = some tail from by
      intro tail
      rfl) suffix4894
  | decide +kernel

theorem ok_root_1_8_7_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.r.l.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.l.l T5_7.r.l suffix4894 = some suffix4895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.r.l.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.l.l T5_7.r.l ([1815817562445838258] ++ tail) = some tail from by
      intro tail
      rfl) suffix4895
  | decide +kernel

theorem ok_root_1_8_7_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.r.r.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.l.l T5_7.r.r suffix4895 = some suffix4895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.r.r.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.l.l T5_7.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4895
  | decide +kernel

theorem ok_root_1_8_7_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.r.l.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.l.r T5_7.r.l suffix4895 = some suffix4928 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.r.l.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.l.r T5_7.r.l ([0, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix4928
  | decide +kernel

theorem ok_root_1_8_7_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.r.r.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.l.r T5_7.r.r suffix4928 = some suffix4929 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.r.r.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.l.r T5_7.r.r ([4896936037227582] ++ tail) = some tail from by
      intro tail
      rfl) suffix4929
  | decide +kernel

theorem ok_root_1_8_7_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.r.l.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.l.l T5_7.r.l suffix4929 = some suffix4930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.r.l.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.l.l T5_7.r.l ([5171242256463498] ++ tail) = some tail from by
      intro tail
      rfl) suffix4930
  | decide +kernel

theorem ok_root_1_8_7_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.r.r.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.l.l T5_7.r.r suffix4930 = some suffix4930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.r.r.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.l.l T5_7.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4930
  | decide +kernel

theorem ok_root_1_8_7_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.r.l.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.l.r T5_7.r.l suffix4930 = some suffix4962 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.r.l.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.l.r T5_7.r.l ([0, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix4962
  | decide +kernel

theorem ok_root_1_8_7_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.r.r.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.l.r T5_7.r.r suffix4962 = some suffix4963 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.r.r.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.l.r T5_7.r.r ([5896605785291106] ++ tail) = some tail from by
      intro tail
      rfl) suffix4963
  | decide +kernel

theorem ok_root_1_8_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_0.r T2_10.l T3_1.r T4_8.l T5_7.r suffix4688 = some suffix4963 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_10.l T3_1.r T4_8.l T5_7.r suffix4689 = some suffix4963
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4798)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4758)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4735)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4709)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4708)
            · exact ok_root_1_8_7_b21_b0
            · exact ok_root_1_8_7_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4734)
            · exact ok_root_1_8_7_b21_b2
            · exact ok_root_1_8_7_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4736)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4736)
            · exact ok_root_1_8_7_b21_b4
            · exact ok_root_1_8_7_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4757)
            · exact ok_root_1_8_7_b21_b6
            · exact ok_root_1_8_7_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4781)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4759)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4759)
            · exact ok_root_1_8_7_b21_b8
            · exact ok_root_1_8_7_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4780)
            · exact ok_root_1_8_7_b21_b10
            · exact ok_root_1_8_7_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4782)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4782)
            · exact ok_root_1_8_7_b21_b12
            · exact ok_root_1_8_7_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4797)
            · exact ok_root_1_8_7_b21_b14
            · exact ok_root_1_8_7_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4894)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4858)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4824)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4823)
            · exact ok_root_1_8_7_b21_b16
            · exact ok_root_1_8_7_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4857)
            · exact ok_root_1_8_7_b21_b18
            · exact ok_root_1_8_7_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4860)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4859)
            · exact ok_root_1_8_7_b21_b20
            · exact ok_root_1_8_7_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4893)
            · exact ok_root_1_8_7_b21_b22
            · exact ok_root_1_8_7_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4929)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4895)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4895)
            · exact ok_root_1_8_7_b21_b24
            · exact ok_root_1_8_7_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4928)
            · exact ok_root_1_8_7_b21_b26
            · exact ok_root_1_8_7_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4930)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4930)
            · exact ok_root_1_8_7_b21_b28
            · exact ok_root_1_8_7_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4962)
            · exact ok_root_1_8_7_b21_b30
            · exact ok_root_1_8_7_b21_b31

theorem ok_root_1_8_7_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.r.l T5_7.l.l suffix4964 = some suffix4997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.r.l T5_7.l.l ([0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 567, 947, 567, 947, 947, 947, 567, 947, 715, 947, 947, 947, 947, 947, 947] ++ tail) = some tail from by
      intro tail
      rfl) suffix4997
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_10
