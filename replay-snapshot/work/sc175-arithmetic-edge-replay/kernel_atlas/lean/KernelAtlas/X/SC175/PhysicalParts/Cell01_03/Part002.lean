import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_03.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_3_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_1.l.v) T1_1.l T2_3.l T3_8.l T4_3.l T5_1.l suffix2195 = some suffix2198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_1.l.v) T1_1.l T2_3.l T3_8.l T4_3.l T5_1.l ([0, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2198
  | decide +kernel

theorem ok_root_8_3_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_1.r.v) T1_1.l T2_3.l T3_8.l T4_3.l T5_1.r suffix2198 = some suffix2198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_1.r.v) T1_1.l T2_3.l T3_8.l T4_3.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2198
  | decide +kernel

theorem ok_root_8_3_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_1.l.v) T1_1.l T2_3.l T3_8.l T4_3.r T5_1.l suffix2198 = some suffix2208 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_1.l.v) T1_1.l T2_3.l T3_8.l T4_3.r T5_1.l ([0, 13, 13, 13, 13, 2030133878762637522, 13, 2701091056516668434, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2208
  | decide +kernel

theorem ok_root_8_3_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_1.r.v) T1_1.l T2_3.l T3_8.l T4_3.r T5_1.r suffix2208 = some suffix2209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_1.r.v) T1_1.l T2_3.l T3_8.l T4_3.r T5_1.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2209
  | decide +kernel

theorem ok_root_8_3_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_1.l.v) T1_1.l T2_3.l T3_8.r T4_3.l T5_1.l suffix2209 = some suffix2211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_1.l.v) T1_1.l T2_3.l T3_8.r T4_3.l T5_1.l ([0, 1143091878461169134] ++ tail) = some tail from by
      intro tail
      rfl) suffix2211
  | decide +kernel

theorem ok_root_8_3_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_1.r.v) T1_1.l T2_3.l T3_8.r T4_3.l T5_1.r suffix2211 = some suffix2211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_1.r.v) T1_1.l T2_3.l T3_8.r T4_3.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2211
  | decide +kernel

theorem ok_root_8_3_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_1.l.v) T1_1.l T2_3.l T3_8.r T4_3.r T5_1.l suffix2211 = some suffix2224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_1.l.v) T1_1.l T2_3.l T3_8.r T4_3.r T5_1.l ([0, 495110093220261302, 639401202721049490, 1219837789673819058, 13, 1337151281917430114, 13, 8783250026626958, 108082377881709806, 1508156127028226562, 13, 13, 288226071145630490] ++ tail) = some tail from by
      intro tail
      rfl) suffix2224
  | decide +kernel

theorem ok_root_8_3_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_1.r.v) T1_1.l T2_3.l T3_8.r T4_3.r T5_1.r suffix2224 = some suffix2225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_1.r.v) T1_1.l T2_3.l T3_8.r T4_3.r T5_1.r ([2552291950876854658] ++ tail) = some tail from by
      intro tail
      rfl) suffix2225
  | decide +kernel

theorem ok_root_8_3_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.l.v) T1_1.l T2_3.r T3_8.l T4_3.l T5_1.l suffix2225 = some suffix2235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.l.v) T1_1.l T2_3.r T3_8.l T4_3.l T5_1.l ([0, 13, 13, 2453089614053517522, 13, 13, 13, 2960017250941500434, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2235
  | decide +kernel

theorem ok_root_8_3_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.r.v) T1_1.l T2_3.r T3_8.l T4_3.l T5_1.r suffix2235 = some suffix2235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.r.v) T1_1.l T2_3.r T3_8.l T4_3.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2235
  | decide +kernel

theorem ok_root_8_3_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.r.v).add T5_1.l.v) T1_1.l T2_3.r T3_8.l T4_3.r T5_1.l suffix2235 = some suffix2342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.r.v).add T5_1.l.v) T1_1.l T2_3.r T3_8.l T4_3.r T5_1.l ([0, 13, 13, 0, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 13, 0, 703, 13, 13, 703, 703, 703, 719, 703, 13, 13, 13, 703, 703, 703, 703, 703, 703, 703, 13, 703, 703, 703, 13, 13, 13, 0, 703, 703, 13, 703, 703, 703, 703, 13, 13, 13, 703, 13, 703, 703, 703, 703, 703, 13, 13, 703, 703, 703, 13, 0, 703, 13, 3282169759729217566, 13, 703, 703, 703, 719, 3493614642057281566, 13, 3417018530060525574, 13, 703, 13, 719, 719, 703, 13, 703, 703, 703, 703, 13, 13, 703, 703, 703, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2342
  | decide +kernel

theorem ok_root_8_3_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.r.v).add T5_1.r.v) T1_1.l T2_3.r T3_8.l T4_3.r T5_1.r suffix2342 = some suffix2343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.r.v).add T5_1.r.v) T1_1.l T2_3.r T3_8.l T4_3.r T5_1.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2343
  | decide +kernel

theorem ok_root_8_3_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.l.v).add T5_1.l.v) T1_1.l T2_3.r T3_8.r T4_3.l T5_1.l suffix2343 = some suffix2356 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.l.v).add T5_1.l.v) T1_1.l T2_3.r T3_8.r T4_3.l T5_1.l ([0, 1921612082135358902, 1948809601425140658, 13, 1115797945980034958, 2686766622119091090, 2705000922661161314, 13, 2191494186467949806, 2615069753894763290, 13, 13, 1777958688692431362] ++ tail) = some tail from by
      intro tail
      rfl) suffix2356
  | decide +kernel

theorem ok_root_8_3_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.l.v).add T5_1.r.v) T1_1.l T2_3.r T3_8.r T4_3.l T5_1.r suffix2356 = some suffix2356 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.l.v).add T5_1.r.v) T1_1.l T2_3.r T3_8.r T4_3.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2356
  | decide +kernel

theorem ok_root_8_3_1_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_3.r.l T5_1.l.l suffix2357 = some suffix2390 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_3.r.l T5_1.l.l ([0, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703] ++ tail) = some tail from by
      intro tail
      rfl) suffix2390
  | decide +kernel

theorem ok_root_8_3_1_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_3.r.l T5_1.l.r suffix2390 = some suffix2391 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_3.r.l T5_1.l.r ([2453318312639670314] ++ tail) = some tail from by
      intro tail
      rfl) suffix2391
  | decide +kernel

theorem ok_root_8_3_1_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_3.r.r T5_1.l.l suffix2391 = some suffix2424 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_3.r.r T5_1.l.l ([0, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703] ++ tail) = some tail from by
      intro tail
      rfl) suffix2424
  | decide +kernel

theorem ok_root_8_3_1_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_3.r.r T5_1.l.r suffix2424 = some suffix2425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_3.r.r T5_1.l.r ([2507497847425853058] ++ tail) = some tail from by
      intro tail
      rfl) suffix2425
  | decide +kernel

theorem ok_root_8_3_1_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_3.r.l T5_1.l.l suffix2425 = some suffix2454 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_3.r.l T5_1.l.l ([0, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703] ++ tail) = some tail from by
      intro tail
      rfl) suffix2454
  | decide +kernel

theorem ok_root_8_3_1_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_3.r.l T5_1.l.r suffix2454 = some suffix2455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_3.r.l T5_1.l.r ([2012137073306122898] ++ tail) = some tail from by
      intro tail
      rfl) suffix2455
  | decide +kernel

theorem ok_root_8_3_1_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_3.r.r T5_1.l.l suffix2455 = some suffix2488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_3.r.r T5_1.l.l ([0, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703] ++ tail) = some tail from by
      intro tail
      rfl) suffix2488
  | decide +kernel

theorem ok_root_8_3_1_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_3.r.r T5_1.l.r suffix2488 = some suffix2489 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_3.r.r T5_1.l.r ([2021311397993416858] ++ tail) = some tail from by
      intro tail
      rfl) suffix2489
  | decide +kernel

theorem ok_root_8_3_1_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_3.r.l T5_1.l.l suffix2489 = some suffix2522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_3.r.l T5_1.l.l ([0, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 331, 703, 703, 703, 331, 703, 703, 703] ++ tail) = some tail from by
      intro tail
      rfl) suffix2522
  | decide +kernel

theorem ok_root_8_3_1_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_3.r.l T5_1.l.r suffix2522 = some suffix2523 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_3.r.l T5_1.l.r ([2840443162757572290] ++ tail) = some tail from by
      intro tail
      rfl) suffix2523
  | decide +kernel

theorem ok_root_8_3_1_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_3.r.r T5_1.l.l suffix2523 = some suffix2556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_3.r.r T5_1.l.l ([0, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703] ++ tail) = some tail from by
      intro tail
      rfl) suffix2556
  | decide +kernel

theorem ok_root_8_3_1_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_3.r.r T5_1.l.r suffix2556 = some suffix2557 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_3.r.r T5_1.l.r ([2867640682206520578] ++ tail) = some tail from by
      intro tail
      rfl) suffix2557
  | decide +kernel

theorem ok_root_8_3_1_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_3.r.l T5_1.l.l suffix2557 = some suffix2590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_3.r.l T5_1.l.l ([0, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 331, 703, 703, 703, 703, 703, 703, 703] ++ tail) = some tail from by
      intro tail
      rfl) suffix2590
  | decide +kernel

theorem ok_root_8_3_1_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_3.r.l T5_1.l.r suffix2590 = some suffix2591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_3.r.l T5_1.l.r ([2588267972297373978] ++ tail) = some tail from by
      intro tail
      rfl) suffix2591
  | decide +kernel

theorem ok_root_8_3_1_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_3.r.r T5_1.l.l suffix2591 = some suffix2624 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_3.r.r T5_1.l.l ([0, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703] ++ tail) = some tail from by
      intro tail
      rfl) suffix2624
  | decide +kernel

theorem ok_root_8_3_1_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_3.r.r T5_1.l.r suffix2624 = some suffix2657 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_3.r.r T5_1.l.r ([0, 703, 719, 703, 719, 703, 719, 703, 719, 703, 719, 703, 719, 703, 719, 719, 719, 703, 703, 703, 719, 703, 13, 703, 719, 703, 13, 703, 719, 703, 13, 703, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix2657
  | decide +kernel

theorem ok_root_8_3_1_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_3.r.l T5_1.l.l suffix2657 = some suffix2658 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_3.r.l T5_1.l.l ([1814137018727401514] ++ tail) = some tail from by
      intro tail
      rfl) suffix2658
  | decide +kernel

theorem ok_root_8_3_1_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_3.r.l T5_1.l.r suffix2658 = some suffix2659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_3.r.l T5_1.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2659
  | decide +kernel

theorem ok_root_8_3_1_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_3.r.r T5_1.l.l suffix2659 = some suffix2660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_3.r.r T5_1.l.l ([1886317757891831490] ++ tail) = some tail from by
      intro tail
      rfl) suffix2660
  | decide +kernel

theorem ok_root_8_3_1_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_3.r.r T5_1.l.r suffix2660 = some suffix2661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_3.r.r T5_1.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2661
  | decide +kernel

theorem ok_root_8_3_1_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_8.r.r T4_3.r.l T5_1.l.l suffix2661 = some suffix2662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_8.r.r T4_3.r.l T5_1.l.l ([1026358927821630098] ++ tail) = some tail from by
      intro tail
      rfl) suffix2662
  | decide +kernel

theorem ok_root_8_3_1_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_8.r.r T4_3.r.l T5_1.l.r suffix2662 = some suffix2662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_8.r.r T4_3.r.l T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2662
  | decide +kernel

theorem ok_root_8_3_1_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_8.r.r T4_3.r.r T5_1.l.l suffix2662 = some suffix2663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_8.r.r T4_3.r.r T5_1.l.l ([1026543645461047578] ++ tail) = some tail from by
      intro tail
      rfl) suffix2663
  | decide +kernel

theorem ok_root_8_3_1_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_8.r.r T4_3.r.r T5_1.l.r suffix2663 = some suffix2664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_8.r.r T4_3.r.r T5_1.l.r ([1850236184620369930] ++ tail) = some tail from by
      intro tail
      rfl) suffix2664
  | decide +kernel

theorem ok_root_8_3_1_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_8.r.l T4_3.r.l T5_1.l.l suffix2664 = some suffix2665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_8.r.l T4_3.r.l T5_1.l.l ([2300332264566998658] ++ tail) = some tail from by
      intro tail
      rfl) suffix2665
  | decide +kernel

theorem ok_root_8_3_1_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_8.r.l T4_3.r.l T5_1.l.r suffix2665 = some suffix2666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_8.r.l T4_3.r.l T5_1.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2666
  | decide +kernel

theorem ok_root_8_3_1_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_8.r.l T4_3.r.r T5_1.l.l suffix2666 = some suffix2667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_8.r.l T4_3.r.r T5_1.l.l ([2372521799862174978] ++ tail) = some tail from by
      intro tail
      rfl) suffix2667
  | decide +kernel

theorem ok_root_8_3_1_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_8.r.l T4_3.r.r T5_1.l.r suffix2667 = some suffix2668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_8.r.l T4_3.r.r T5_1.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2668
  | decide +kernel

theorem ok_root_8_3_1_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_8.r.r T4_3.r.l T5_1.l.l suffix2668 = some suffix2669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_8.r.r T4_3.r.l T5_1.l.l ([1769101022776264858] ++ tail) = some tail from by
      intro tail
      rfl) suffix2669
  | decide +kernel

theorem ok_root_8_3_1_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_8.r.r T4_3.r.l T5_1.l.r suffix2669 = some suffix2670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_8.r.r T4_3.r.l T5_1.l.r ([2237281870034872330] ++ tail) = some tail from by
      intro tail
      rfl) suffix2670
  | decide +kernel

theorem ok_root_8_3_1_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_8.r.r T4_3.r.r T5_1.l.l suffix2670 = some suffix2703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_8.r.r T4_3.r.r T5_1.l.l ([0, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703] ++ tail) = some tail from by
      intro tail
      rfl) suffix2703
  | decide +kernel

theorem ok_root_8_3_1_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_8.r.r T4_3.r.r T5_1.l.r suffix2703 = some suffix2704 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_8.r.r T4_3.r.r T5_1.l.r ([2264409020764743354] ++ tail) = some tail from by
      intro tail
      rfl) suffix2704
  | decide +kernel

theorem ok_root_8_3_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.r.v).add T5_1.l.v) T1_1.l T2_3.r T3_8.r T4_3.r T5_1.l suffix2356 = some suffix2704 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_3.r T3_8.r T4_3.r T5_1.l suffix2357 = some suffix2704
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2657)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2489)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2425)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2391)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2390)
            · exact ok_root_8_3_1_b14_b0
            · exact ok_root_8_3_1_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2424)
            · exact ok_root_8_3_1_b14_b2
            · exact ok_root_8_3_1_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2455)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2454)
            · exact ok_root_8_3_1_b14_b4
            · exact ok_root_8_3_1_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2488)
            · exact ok_root_8_3_1_b14_b6
            · exact ok_root_8_3_1_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2557)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2523)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2522)
            · exact ok_root_8_3_1_b14_b8
            · exact ok_root_8_3_1_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2556)
            · exact ok_root_8_3_1_b14_b10
            · exact ok_root_8_3_1_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2591)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2590)
            · exact ok_root_8_3_1_b14_b12
            · exact ok_root_8_3_1_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2624)
            · exact ok_root_8_3_1_b14_b14
            · exact ok_root_8_3_1_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2664)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2661)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2659)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2658)
            · exact ok_root_8_3_1_b14_b16
            · exact ok_root_8_3_1_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2660)
            · exact ok_root_8_3_1_b14_b18
            · exact ok_root_8_3_1_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2662)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2662)
            · exact ok_root_8_3_1_b14_b20
            · exact ok_root_8_3_1_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2663)
            · exact ok_root_8_3_1_b14_b22
            · exact ok_root_8_3_1_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2668)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2666)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2665)
            · exact ok_root_8_3_1_b14_b24
            · exact ok_root_8_3_1_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2667)
            · exact ok_root_8_3_1_b14_b26
            · exact ok_root_8_3_1_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2670)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2669)
            · exact ok_root_8_3_1_b14_b28
            · exact ok_root_8_3_1_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2703)
            · exact ok_root_8_3_1_b14_b30
            · exact ok_root_8_3_1_b14_b31

theorem ok_root_8_3_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.r.v).add T5_1.r.v) T1_1.l T2_3.r T3_8.r T4_3.r T5_1.r suffix2704 = some suffix2705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.r.v).add T5_1.r.v) T1_1.l T2_3.r T3_8.r T4_3.r T5_1.r ([2768455937086408682] ++ tail) = some tail from by
      intro tail
      rfl) suffix2705
  | decide +kernel

theorem ok_root_8_3_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_1.l.v) T1_1.r T2_3.l T3_8.l T4_3.l T5_1.l suffix2705 = some suffix2705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_1.l.v) T1_1.r T2_3.l T3_8.l T4_3.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2705
  | decide +kernel

theorem ok_root_8_3_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_1.r.v) T1_1.r T2_3.l T3_8.l T4_3.l T5_1.r suffix2705 = some suffix2705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_1.r.v) T1_1.r T2_3.l T3_8.l T4_3.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2705
  | decide +kernel

theorem ok_root_8_3_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_1.l.v) T1_1.r T2_3.l T3_8.l T4_3.r T5_1.l suffix2705 = some suffix2705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_1.l.v) T1_1.r T2_3.l T3_8.l T4_3.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2705
  | decide +kernel

theorem ok_root_8_3_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_1.r.v) T1_1.r T2_3.l T3_8.l T4_3.r T5_1.r suffix2705 = some suffix2705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_1.r.v) T1_1.r T2_3.l T3_8.l T4_3.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2705
  | decide +kernel

theorem ok_root_8_3_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_1.l.v) T1_1.r T2_3.l T3_8.r T4_3.l T5_1.l suffix2705 = some suffix2705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_1.l.v) T1_1.r T2_3.l T3_8.r T4_3.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2705
  | decide +kernel

theorem ok_root_8_3_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_1.r.v) T1_1.r T2_3.l T3_8.r T4_3.l T5_1.r suffix2705 = some suffix2705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_1.r.v) T1_1.r T2_3.l T3_8.r T4_3.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2705
  | decide +kernel

theorem ok_root_8_3_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_1.l.v) T1_1.r T2_3.l T3_8.r T4_3.r T5_1.l suffix2705 = some suffix2705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_1.l.v) T1_1.r T2_3.l T3_8.r T4_3.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2705
  | decide +kernel

theorem ok_root_8_3_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_1.r.v) T1_1.r T2_3.l T3_8.r T4_3.r T5_1.r suffix2705 = some suffix2705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_1.r.v) T1_1.r T2_3.l T3_8.r T4_3.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2705
  | decide +kernel

theorem ok_root_8_3_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.l.v) T1_1.r T2_3.r T3_8.l T4_3.l T5_1.l suffix2705 = some suffix2706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.l.v) T1_1.r T2_3.r T3_8.l T4_3.l T5_1.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2706
  | decide +kernel

theorem ok_root_8_3_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.r.v) T1_1.r T2_3.r T3_8.l T4_3.l T5_1.r suffix2706 = some suffix2706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.r.v) T1_1.r T2_3.r T3_8.l T4_3.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2706
  | decide +kernel

theorem ok_root_8_3_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.l.v).add T4_3.r.v).add T5_1.l.v) T1_1.r T2_3.r T3_8.l T4_3.r T5_1.l suffix2706 = some suffix2707 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.l.v).add T4_3.r.v).add T5_1.l.v) T1_1.r T2_3.r T3_8.l T4_3.r T5_1.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2707
  | decide +kernel

theorem ok_root_8_3_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.l.v).add T4_3.r.v).add T5_1.r.v) T1_1.r T2_3.r T3_8.l T4_3.r T5_1.r suffix2707 = some suffix2707 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.l.v).add T4_3.r.v).add T5_1.r.v) T1_1.r T2_3.r T3_8.l T4_3.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2707
  | decide +kernel

theorem ok_root_8_3_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.r.v).add T4_3.l.v).add T5_1.l.v) T1_1.r T2_3.r T3_8.r T4_3.l T5_1.l suffix2707 = some suffix2708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.r.v).add T4_3.l.v).add T5_1.l.v) T1_1.r T2_3.r T3_8.r T4_3.l T5_1.l ([1912745619452291458] ++ tail) = some tail from by
      intro tail
      rfl) suffix2708
  | decide +kernel

theorem ok_root_8_3_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.r.v).add T4_3.l.v).add T5_1.r.v) T1_1.r T2_3.r T3_8.r T4_3.l T5_1.r suffix2708 = some suffix2708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.r.v).add T4_3.l.v).add T5_1.r.v) T1_1.r T2_3.r T3_8.r T4_3.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2708
  | decide +kernel

theorem ok_root_8_3_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.r.v).add T4_3.r.v).add T5_1.l.v) T1_1.r T2_3.r T3_8.r T4_3.r T5_1.l suffix2708 = some suffix2709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.r.v).add T4_3.r.v).add T5_1.l.v) T1_1.r T2_3.r T3_8.r T4_3.r T5_1.l ([1966986727065544682] ++ tail) = some tail from by
      intro tail
      rfl) suffix2709
  | decide +kernel

theorem ok_root_8_3_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.r.v).add T4_3.r.v).add T5_1.r.v) T1_1.r T2_3.r T3_8.r T4_3.r T5_1.r suffix2709 = some suffix2710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.r.v).add T4_3.r.v).add T5_1.r.v) T1_1.r T2_3.r T3_8.r T4_3.r T5_1.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2710
  | decide +kernel

theorem ok_root_8_3_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_3.v).add T3_8.v).add T4_3.v).add T5_1.v) T1_1 T2_3 T3_8 T4_3 T5_1 suffix2194 = some suffix2710 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_3 T3_8 T4_3 T5_1 suffix2195 = some suffix2710
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2705)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2225)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2209)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2198)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2198)
            · exact ok_root_8_3_1_b0
            · exact ok_root_8_3_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2208)
            · exact ok_root_8_3_1_b2
            · exact ok_root_8_3_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2211)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2211)
            · exact ok_root_8_3_1_b4
            · exact ok_root_8_3_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2224)
            · exact ok_root_8_3_1_b6
            · exact ok_root_8_3_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2343)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2235)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2235)
            · exact ok_root_8_3_1_b8
            · exact ok_root_8_3_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2342)
            · exact ok_root_8_3_1_b10
            · exact ok_root_8_3_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2356)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2356)
            · exact ok_root_8_3_1_b12
            · exact ok_root_8_3_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2704)
            · exact ok_root_8_3_1_b14
            · exact ok_root_8_3_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2705)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2705)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2705)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2705)
            · exact ok_root_8_3_1_b16
            · exact ok_root_8_3_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2705)
            · exact ok_root_8_3_1_b18
            · exact ok_root_8_3_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2705)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2705)
            · exact ok_root_8_3_1_b20
            · exact ok_root_8_3_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2705)
            · exact ok_root_8_3_1_b22
            · exact ok_root_8_3_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2707)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2706)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2706)
            · exact ok_root_8_3_1_b24
            · exact ok_root_8_3_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2707)
            · exact ok_root_8_3_1_b26
            · exact ok_root_8_3_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2708)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2708)
            · exact ok_root_8_3_1_b28
            · exact ok_root_8_3_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2709)
            · exact ok_root_8_3_1_b30
            · exact ok_root_8_3_1_b31

theorem ok_root_8_3_2 : run_root_8_3 T5_2 suffix2710 = some suffix2711 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_2 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2711
  | decide +kernel

theorem ok_root_8_3_3 : run_root_8_3 T5_3 suffix2711 = some suffix2711 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2711
  | decide +kernel

theorem ok_root_8_3_4 : run_root_8_3 T5_4 suffix2711 = some suffix2711 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2711
  | decide +kernel

theorem ok_root_8_3_5 : run_root_8_3 T5_5 suffix2711 = some suffix2711 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2711
  | decide +kernel

theorem ok_root_8_3_6 : run_root_8_3 T5_6 suffix2711 = some suffix2711 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2711
  | decide +kernel

theorem ok_root_8_3_7 : run_root_8_3 T5_7 suffix2711 = some suffix2711 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2711
  | decide +kernel

theorem ok_root_8_3_8 : run_root_8_3 T5_8 suffix2711 = some suffix2711 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2711
  | decide +kernel

theorem ok_root_8_3_9 : run_root_8_3 T5_9 suffix2711 = some suffix2711 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2711
  | decide +kernel

theorem ok_root_8_3_10 : run_root_8_3 T5_10 suffix2711 = some suffix2711 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2711
  | decide +kernel

theorem ok_root_8_3_11 : run_root_8_3 T5_11 suffix2711 = some suffix2718 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_11 ([0, 1060556961603452030, 21, 0, 1578444629256436146, 15458527904210038, 601348666157185738] ++ tail) = some tail from by
      intro tail
      rfl) suffix2718
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix161 = some suffix2718 := by
  have h12 : allH [] run_root_8_3 suffix2718 = some suffix2718 := rfl
  have h11 := prepend (f := run_root_8_3) ok_root_8_3_11 h12
  have h10 := prepend (f := run_root_8_3) ok_root_8_3_10 h11
  have h9 := prepend (f := run_root_8_3) ok_root_8_3_9 h10
  have h8 := prepend (f := run_root_8_3) ok_root_8_3_8 h9
  have h7 := prepend (f := run_root_8_3) ok_root_8_3_7 h8
  have h6 := prepend (f := run_root_8_3) ok_root_8_3_6 h7
  have h5 := prepend (f := run_root_8_3) ok_root_8_3_5 h6
  have h4 := prepend (f := run_root_8_3) ok_root_8_3_4 h5
  have h3 := prepend (f := run_root_8_3) ok_root_8_3_3 h4
  have h2 := prepend (f := run_root_8_3) ok_root_8_3_2 h3
  have h1 := prepend (f := run_root_8_3) ok_root_8_3_1 h2
  have h0 := prepend (f := run_root_8_3) ok_root_8_3_0 h1
  exact h0

noncomputable def run_root_8_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_3.v).add T3_8.v).add T4_4.v).add v.v) T1_1 T2_3 T3_8 T4_4 v

theorem ok_root_8_4_0 : run_root_8_4 T5_0 suffix2718 = some suffix2926 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_0 ([0, 0, 1508526230352164386, 1124135018888514482, 0, 9, 252198624388012514, 322995671108975586, 8415696928160698, 9, 2146311070396225538, 0, 1876763097608107514, 2463025185821815302, 2723281120635384302, 3120005546153455622, 2697080039726788862, 0, 1416781145406773666, 1052033723558472362, 1857984392487819170, 1443618261440723282, 845298887264917826, 0, 1282094939554371770, 0, 703, 703, 719, 719, 703, 703, 719, 719, 703, 703, 719, 719, 703, 703, 719, 719, 703, 703, 703, 703, 719, 703, 703, 719, 703, 703, 719, 719, 1769463158574937070, 746131760302127786, 0, 703, 703, 719, 719, 719, 719, 719, 719, 703, 703, 719, 719, 719, 703, 719, 719, 703, 703, 719, 719, 719, 703, 719, 719, 703, 703, 719, 719, 703, 703, 719, 719, 1088440439045036362, 684149188878710690, 1966562797818926354, 0, 703, 703, 719, 719, 703, 703, 719, 719, 719, 719, 719, 719, 719, 703, 719, 719, 703, 703, 719, 719, 703, 703, 719, 719, 719, 703, 719, 719, 703, 703, 719, 719, 2164870749364319190, 2669901369221050406, 0, 1407694948818655474, 719, 1515860427403409482, 719, 1173472729852004890, 719, 1299643793673361770, 719, 275, 275, 1875981297595561738, 719, 275, 275, 1632716695002044530, 719, 1043378080262224098, 719, 719, 809111915190164002, 719, 989264644838463858, 737441048597797130, 1435076855684683618, 275, 5, 1498632570550605074, 275, 275, 1326902666906097746, 1151640229971048322, 0, 703, 703, 719, 719, 719, 703, 719, 719, 275, 703, 719, 719, 275, 275, 719, 719, 703, 703, 719, 719, 703, 703, 719, 719, 703, 703, 719, 719, 275, 275, 719, 719, 1570176108542195498, 1643169430303142822, 368949768182790306, 1089867112966075898, 8284158865832674, 63047183451355490, 360285050425219002, 1427101669132334186, 2021979899903488558, 2238284872135208974, 206794119735916570, 909723402799396298, 854996021476677314, 1184443366079566830, 1940372173146977330, 495391953731172050] ++ tail) = some tail from by
      intro tail
      rfl) suffix2926
  | decide +kernel

theorem ok_root_8_4_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_3.l T3_8.l T4_4.l T5_1.l suffix2927 = some suffix2930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_3.l T3_8.l T4_4.l T5_1.l ([0, 2345720103794836706, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2930
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_03
