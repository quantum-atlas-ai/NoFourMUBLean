import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_00.Part003

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_8_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_8.l.v).add T5_3.l.v) T1_10.l T2_0.l T3_3.l T4_8.l T5_3.l suffix2480 = some suffix2493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_8.l.v).add T5_3.l.v) T1_10.l T2_0.l T3_3.l T4_8.l T5_3.l ([0, 2633501880472110394, 2525872885858910822, 1715145866250086426, 1143910190024926514, 3218666367064277870, 1, 2642188383561057818, 2462884064565166454, 2381361873781024210, 2867517537256473698, 2336255509324605010, 2156524940300567510] ++ tail) = some tail from by
      intro tail
      rfl) suffix2493
  | decide +kernel

theorem ok_root_3_8_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_8.l.v).add T5_3.r.v) T1_10.l T2_0.l T3_3.l T4_8.l T5_3.r suffix2493 = some suffix2496 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_8.l.v).add T5_3.r.v) T1_10.l T2_0.l T3_3.l T4_8.l T5_3.r ([0, 936745718124884734, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2496
  | decide +kernel

theorem ok_root_3_8_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_8.r.v).add T5_3.l.v) T1_10.l T2_0.l T3_3.l T4_8.r T5_3.l suffix2496 = some suffix2501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_8.r.v).add T5_3.l.v) T1_10.l T2_0.l T3_3.l T4_8.r T5_3.l ([0, 377700935834696774, 8591183112022522, 1741416519046592930, 612081866728380186] ++ tail) = some tail from by
      intro tail
      rfl) suffix2501
  | decide +kernel

theorem ok_root_3_8_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_8.r.v).add T5_3.r.v) T1_10.l T2_0.l T3_3.l T4_8.r T5_3.r suffix2501 = some suffix2503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_8.r.v).add T5_3.r.v) T1_10.l T2_0.l T3_3.l T4_8.r T5_3.r ([0, 63048576043508510] ++ tail) = some tail from by
      intro tail
      rfl) suffix2503
  | decide +kernel

theorem ok_root_3_8_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_8.l.v).add T5_3.l.v) T1_10.l T2_0.l T3_3.r T4_8.l T5_3.l suffix2503 = some suffix2504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_8.l.v).add T5_3.l.v) T1_10.l T2_0.l T3_3.r T4_8.l T5_3.l ([2128603907949813766] ++ tail) = some tail from by
      intro tail
      rfl) suffix2504
  | decide +kernel

theorem ok_root_3_8_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_8.l.v).add T5_3.r.v) T1_10.l T2_0.l T3_3.r T4_8.l T5_3.r suffix2504 = some suffix2504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_8.l.v).add T5_3.r.v) T1_10.l T2_0.l T3_3.r T4_8.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2504
  | decide +kernel

theorem ok_root_3_8_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_8.r.v).add T5_3.l.v) T1_10.l T2_0.l T3_3.r T4_8.r T5_3.l suffix2504 = some suffix2507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_8.r.v).add T5_3.l.v) T1_10.l T2_0.l T3_3.r T4_8.r T5_3.l ([0, 9, 2362684964342875146] ++ tail) = some tail from by
      intro tail
      rfl) suffix2507
  | decide +kernel

theorem ok_root_3_8_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_8.r.v).add T5_3.r.v) T1_10.l T2_0.l T3_3.r T4_8.r T5_3.r suffix2507 = some suffix2508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_8.r.v).add T5_3.r.v) T1_10.l T2_0.l T3_3.r T4_8.r T5_3.r ([1471185116958171142] ++ tail) = some tail from by
      intro tail
      rfl) suffix2508
  | decide +kernel

theorem ok_root_3_8_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_8.l.v).add T5_3.l.v) T1_10.l T2_0.r T3_3.l T4_8.l T5_3.l suffix2508 = some suffix2509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_8.l.v).add T5_3.l.v) T1_10.l T2_0.r T3_3.l T4_8.l T5_3.l ([1589115368010810302] ++ tail) = some tail from by
      intro tail
      rfl) suffix2509
  | decide +kernel

theorem ok_root_3_8_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_8.l.v).add T5_3.r.v) T1_10.l T2_0.r T3_3.l T4_8.l T5_3.r suffix2509 = some suffix2509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_8.l.v).add T5_3.r.v) T1_10.l T2_0.r T3_3.l T4_8.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2509
  | decide +kernel

theorem ok_root_3_8_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_8.r.v).add T5_3.l.v) T1_10.l T2_0.r T3_3.l T4_8.r T5_3.l suffix2509 = some suffix2509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_8.r.v).add T5_3.l.v) T1_10.l T2_0.r T3_3.l T4_8.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2509
  | decide +kernel

theorem ok_root_3_8_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_8.r.v).add T5_3.r.v) T1_10.l T2_0.r T3_3.l T4_8.r T5_3.r suffix2509 = some suffix2509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_8.r.v).add T5_3.r.v) T1_10.l T2_0.r T3_3.l T4_8.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2509
  | decide +kernel

theorem ok_root_3_8_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_8.l.v).add T5_3.l.v) T1_10.l T2_0.r T3_3.r T4_8.l T5_3.l suffix2509 = some suffix2510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_8.l.v).add T5_3.l.v) T1_10.l T2_0.r T3_3.r T4_8.l T5_3.l ([2606449943512416294] ++ tail) = some tail from by
      intro tail
      rfl) suffix2510
  | decide +kernel

theorem ok_root_3_8_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_8.l.v).add T5_3.r.v) T1_10.l T2_0.r T3_3.r T4_8.l T5_3.r suffix2510 = some suffix2510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_8.l.v).add T5_3.r.v) T1_10.l T2_0.r T3_3.r T4_8.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2510
  | decide +kernel

theorem ok_root_3_8_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_8.r.v).add T5_3.l.v) T1_10.l T2_0.r T3_3.r T4_8.r T5_3.l suffix2510 = some suffix2511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_8.r.v).add T5_3.l.v) T1_10.l T2_0.r T3_3.r T4_8.r T5_3.l ([1160637331747144826] ++ tail) = some tail from by
      intro tail
      rfl) suffix2511
  | decide +kernel

theorem ok_root_3_8_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_8.r.v).add T5_3.r.v) T1_10.l T2_0.r T3_3.r T4_8.r T5_3.r suffix2511 = some suffix2511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_8.r.v).add T5_3.r.v) T1_10.l T2_0.r T3_3.r T4_8.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2511
  | decide +kernel

theorem ok_root_3_8_3_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.l.l T5_3.l.l suffix2512 = some suffix2545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.l.l T5_3.l.l ([0, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 199, 479, 479, 479, 199, 479, 479, 479, 199, 479, 479, 479, 199, 479, 479, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix2545
  | decide +kernel

theorem ok_root_3_8_3_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.l.l T5_3.l.r suffix2545 = some suffix2576 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.l.l T5_3.l.r ([0, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix2576
  | decide +kernel

theorem ok_root_3_8_3_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.l.r T5_3.l.l suffix2576 = some suffix2609 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.l.r T5_3.l.l ([0, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix2609
  | decide +kernel

theorem ok_root_3_8_3_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.l.r T5_3.l.r suffix2609 = some suffix2641 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.l.r T5_3.l.r ([0, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix2641
  | decide +kernel

theorem ok_root_3_8_3_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.l.l T5_3.l.l suffix2641 = some suffix2674 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.l.l T5_3.l.l ([0, 479, 479, 479, 479, 811, 479, 811, 479, 3173542409650685042, 479, 479, 479, 811, 1, 811, 479, 479, 479, 479, 479, 811, 479, 479, 479, 479, 479, 479, 479, 811, 479, 811, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix2674
  | decide +kernel

theorem ok_root_3_8_3_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.l.l T5_3.l.r suffix2674 = some suffix2691 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.l.l T5_3.l.r ([0, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix2691
  | decide +kernel

theorem ok_root_3_8_3_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.l.r T5_3.l.l suffix2691 = some suffix2724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.l.r T5_3.l.l ([0, 479, 479, 479, 479, 811, 479, 811, 479, 479, 479, 2281847585273248098, 479, 811, 479, 811, 479, 479, 479, 479, 479, 479, 479, 811, 479, 479, 479, 479, 479, 811, 479, 811, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix2724
  | decide +kernel

theorem ok_root_3_8_3_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.l.r T5_3.l.r suffix2724 = some suffix2755 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.l.r T5_3.l.r ([0, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix2755
  | decide +kernel

theorem ok_root_3_8_3_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.l.l T5_3.l.l suffix2755 = some suffix2756 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.l.l T5_3.l.l ([2084370588853544378] ++ tail) = some tail from by
      intro tail
      rfl) suffix2756
  | decide +kernel

theorem ok_root_3_8_3_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.l.l T5_3.l.r suffix2756 = some suffix2757 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.l.l T5_3.l.r ([1868787144415359710] ++ tail) = some tail from by
      intro tail
      rfl) suffix2757
  | decide +kernel

theorem ok_root_3_8_3_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.l.r T5_3.l.l suffix2757 = some suffix2758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.l.r T5_3.l.l ([747399634277198114] ++ tail) = some tail from by
      intro tail
      rfl) suffix2758
  | decide +kernel

theorem ok_root_3_8_3_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.l.r T5_3.l.r suffix2758 = some suffix2759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.l.r T5_3.l.r ([468370734669580002] ++ tail) = some tail from by
      intro tail
      rfl) suffix2759
  | decide +kernel

theorem ok_root_3_8_3_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.l.l T5_3.l.l suffix2759 = some suffix2760 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.l.l T5_3.l.l ([2858571910636250046] ++ tail) = some tail from by
      intro tail
      rfl) suffix2760
  | decide +kernel

theorem ok_root_3_8_3_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.l.l T5_3.l.r suffix2760 = some suffix2761 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.l.l T5_3.l.r ([2858980928576725134] ++ tail) = some tail from by
      intro tail
      rfl) suffix2761
  | decide +kernel

theorem ok_root_3_8_3_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.l.r T5_3.l.l suffix2761 = some suffix2786 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.l.r T5_3.l.l ([0, 2462202367103608682, 479, 9, 479, 811, 811, 811, 811, 811, 479, 811, 479, 811, 479, 811, 479, 811, 2057287418496681634, 811, 1472048165524506778, 811, 811, 811, 811] ++ tail) = some tail from by
      intro tail
      rfl) suffix2786
  | decide +kernel

theorem ok_root_3_8_3_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.l.r T5_3.l.r suffix2786 = some suffix2787 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.l.r T5_3.l.r ([513364048572878854] ++ tail) = some tail from by
      intro tail
      rfl) suffix2787
  | decide +kernel

theorem ok_root_3_8_3_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.l.l T5_3.l.l suffix2787 = some suffix2820 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.l.l T5_3.l.l ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix2820
  | decide +kernel

theorem ok_root_3_8_3_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.l.l T5_3.l.r suffix2820 = some suffix2853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.l.l T5_3.l.r ([0, 479, 479, 479, 479, 479, 479, 479, 479, 199, 479, 479, 479, 199, 479, 479, 479, 199, 479, 199, 479, 199, 479, 199, 479, 199, 479, 199, 479, 199, 199, 199, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix2853
  | decide +kernel

theorem ok_root_3_8_3_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.l.r T5_3.l.l suffix2853 = some suffix2886 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.l.r T5_3.l.l ([0, 479, 479, 479, 479, 479, 479, 479, 479, 199, 479, 479, 479, 199, 479, 479, 479, 199, 199, 479, 479, 199, 199, 479, 479, 199, 199, 479, 479, 199, 199, 199, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix2886
  | decide +kernel

theorem ok_root_3_8_3_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.l.r T5_3.l.r suffix2886 = some suffix2919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.l.r T5_3.l.r ([0, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 199, 479, 479, 479, 199, 479, 479, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix2919
  | decide +kernel

theorem ok_root_3_8_3_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.l.l T5_3.l.l suffix2919 = some suffix2952 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.l.l T5_3.l.l ([0, 199, 199, 199, 479, 811, 479, 479, 479, 199, 199, 199, 199, 199, 479, 811, 479, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix2952
  | decide +kernel

theorem ok_root_3_8_3_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.l.l T5_3.l.r suffix2952 = some suffix2983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.l.l T5_3.l.r ([0, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 199, 479, 199, 479, 479, 479, 479, 479, 199, 479, 199, 479, 199, 479, 199, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix2983
  | decide +kernel

theorem ok_root_3_8_3_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.l.r T5_3.l.l suffix2983 = some suffix3016 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.l.r T5_3.l.l ([0, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 811, 479, 199, 199, 479, 479, 479, 479, 811, 479, 199, 199, 479, 479, 199, 199, 811, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix3016
  | decide +kernel

theorem ok_root_3_8_3_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.l.r T5_3.l.r suffix3016 = some suffix3049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.l.r T5_3.l.r ([0, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 199, 479, 479, 479, 479, 479, 479, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix3049
  | decide +kernel

theorem ok_root_3_8_3_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_8.l.l T5_3.l.l suffix3049 = some suffix3082 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_8.l.l T5_3.l.l ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix3082
  | decide +kernel

theorem ok_root_3_8_3_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_8.l.l T5_3.l.r suffix3082 = some suffix3114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_8.l.l T5_3.l.r ([0, 199, 479, 479, 479, 199, 479, 199, 479, 1364586570353964154, 479, 479, 199, 479, 479, 479, 199, 199, 199, 479, 199, 199, 199, 199, 199, 1035631497664525482, 199, 479, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix3114
  | decide +kernel

theorem ok_root_3_8_3_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_8.l.r T5_3.l.l suffix3114 = some suffix3147 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_8.l.r T5_3.l.l ([0, 199, 479, 21, 479, 199, 199, 479, 479, 21, 479, 21, 21, 199, 479, 21, 479, 199, 199, 199, 479, 199, 199, 199, 199, 199, 199, 21, 21, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix3147
  | decide +kernel

theorem ok_root_3_8_3_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_8.l.r T5_3.l.r suffix3147 = some suffix3179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_8.l.r T5_3.l.r ([0, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 199, 479, 479, 479, 199, 479, 479, 479, 199, 479, 479, 479, 199, 479, 479, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix3179
  | decide +kernel

theorem ok_root_3_8_3_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_8.l.l T5_3.l.l suffix3179 = some suffix3212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_8.l.l T5_3.l.l ([0, 199, 199, 199, 199, 199, 199, 199, 479, 199, 199, 199, 199, 199, 3119833465188164094, 811, 811, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix3212
  | decide +kernel

theorem ok_root_3_8_3_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_8.l.l T5_3.l.r suffix3212 = some suffix3244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_8.l.l T5_3.l.r ([0, 199, 479, 479, 479, 479, 479, 479, 479, 2669970481183142286, 479, 479, 479, 1, 479, 479, 199, 199, 199, 199, 199, 479, 199, 479, 199, 199, 199, 199, 199, 1, 199, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix3244
  | decide +kernel

theorem ok_root_3_8_3_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_8.l.r T5_3.l.l suffix3244 = some suffix3277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_8.l.r T5_3.l.l ([0, 199, 479, 811, 479, 811, 479, 811, 479, 811, 479, 811, 479, 811, 811, 811, 811, 199, 199, 199, 199, 199, 199, 811, 479, 199, 199, 199, 199, 199, 199, 811, 811] ++ tail) = some tail from by
      intro tail
      rfl) suffix3277
  | decide +kernel

theorem ok_root_3_8_3_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_8.l.r T5_3.l.r suffix3277 = some suffix3310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_8.l.r T5_3.l.r ([0, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 199, 479, 479, 479, 199, 479, 479, 479, 199, 479, 479, 479, 199, 479, 479, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix3310
  | decide +kernel

theorem ok_root_3_8_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.l.v).add T4_8.l.v).add T5_3.l.v) T1_10.r T2_0.l T3_3.l T4_8.l T5_3.l suffix2511 = some suffix3310 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_0.l T3_3.l T4_8.l T5_3.l suffix2512 = some suffix3310
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2787)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2755)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2641)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2576)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2545)
            · exact ok_root_3_8_3_b16_b0
            · exact ok_root_3_8_3_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2609)
            · exact ok_root_3_8_3_b16_b2
            · exact ok_root_3_8_3_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2691)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2674)
            · exact ok_root_3_8_3_b16_b4
            · exact ok_root_3_8_3_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2724)
            · exact ok_root_3_8_3_b16_b6
            · exact ok_root_3_8_3_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2759)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2757)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2756)
            · exact ok_root_3_8_3_b16_b8
            · exact ok_root_3_8_3_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2758)
            · exact ok_root_3_8_3_b16_b10
            · exact ok_root_3_8_3_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2761)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2760)
            · exact ok_root_3_8_3_b16_b12
            · exact ok_root_3_8_3_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2786)
            · exact ok_root_3_8_3_b16_b14
            · exact ok_root_3_8_3_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3049)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2919)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2853)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2820)
            · exact ok_root_3_8_3_b16_b16
            · exact ok_root_3_8_3_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2886)
            · exact ok_root_3_8_3_b16_b18
            · exact ok_root_3_8_3_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2983)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2952)
            · exact ok_root_3_8_3_b16_b20
            · exact ok_root_3_8_3_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3016)
            · exact ok_root_3_8_3_b16_b22
            · exact ok_root_3_8_3_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3179)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3114)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3082)
            · exact ok_root_3_8_3_b16_b24
            · exact ok_root_3_8_3_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3147)
            · exact ok_root_3_8_3_b16_b26
            · exact ok_root_3_8_3_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3244)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3212)
            · exact ok_root_3_8_3_b16_b28
            · exact ok_root_3_8_3_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3277)
            · exact ok_root_3_8_3_b16_b30
            · exact ok_root_3_8_3_b16_b31

theorem ok_root_3_8_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.l.v).add T4_8.l.v).add T5_3.r.v) T1_10.r T2_0.l T3_3.l T4_8.l T5_3.r suffix3310 = some suffix3385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.l.v).add T4_8.l.v).add T5_3.r.v) T1_10.r T2_0.l T3_3.l T4_8.l T5_3.r ([0, 2012666344113008646, 369293297551528822, 1, 1602549895110451206, 1697853389297021102, 360285257233626386, 1, 1508649703602581510, 1669857472283669086, 1687766721059861118, 674536223141426722, 1097632738505725370, 2687103254474158086, 0, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 1696514843592356310, 1292020626860536590, 8680214997358234, 593691113131087370, 2399439530823020550, 0, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 1354720027990815310] ++ tail) = some tail from by
      intro tail
      rfl) suffix3385
  | decide +kernel

theorem ok_root_3_8_3_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.r.l T5_3.l.l suffix3386 = some suffix3387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.r.l T5_3.l.l ([8125154031050118] ++ tail) = some tail from by
      intro tail
      rfl) suffix3387
  | decide +kernel

theorem ok_root_3_8_3_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.r.l T5_3.l.r suffix3387 = some suffix3407 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.r.l T5_3.l.r ([0, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix3407
  | decide +kernel

theorem ok_root_3_8_3_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.r.r T5_3.l.l suffix3407 = some suffix3407 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.r.r T5_3.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3407
  | decide +kernel

theorem ok_root_3_8_3_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.r.r T5_3.l.r suffix3407 = some suffix3408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.r.r T5_3.l.r ([7734843003046898] ++ tail) = some tail from by
      intro tail
      rfl) suffix3408
  | decide +kernel

theorem ok_root_3_8_3_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.r.l T5_3.l.l suffix3408 = some suffix3433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.r.l T5_3.l.l ([0, 2065253346607897530, 479, 9, 2488380579578698218, 1822471987965246298, 479, 811, 2218665506792651154, 2010929169738767398, 479, 1677663226474536198, 1078957352301895190, 811, 479, 2226715361628134402, 1911551520348839038, 811, 479, 1308842591030091094, 503199643539087014, 811, 479, 811, 1524865813935299758] ++ tail) = some tail from by
      intro tail
      rfl) suffix3433
  | decide +kernel

theorem ok_root_3_8_3_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.r.l T5_3.l.r suffix3433 = some suffix3460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.r.l T5_3.l.r ([0, 479, 479, 8124956470714126, 479, 479, 1335776468415814806, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix3460
  | decide +kernel

theorem ok_root_3_8_3_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.r.r T5_3.l.l suffix3460 = some suffix3461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.r.r T5_3.l.l ([979852261872114862] ++ tail) = some tail from by
      intro tail
      rfl) suffix3461
  | decide +kernel

theorem ok_root_3_8_3_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.r.r T5_3.l.r suffix3461 = some suffix3462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.r.r T5_3.l.r ([7488918031957038] ++ tail) = some tail from by
      intro tail
      rfl) suffix3462
  | decide +kernel

theorem ok_root_3_8_3_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.r.l T5_3.l.l suffix3462 = some suffix3463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.r.l T5_3.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3463
  | decide +kernel

theorem ok_root_3_8_3_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.r.l T5_3.l.r suffix3463 = some suffix3464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.r.l T5_3.l.r ([8336276149316162] ++ tail) = some tail from by
      intro tail
      rfl) suffix3464
  | decide +kernel

theorem ok_root_3_8_3_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.r.r T5_3.l.l suffix3464 = some suffix3464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.r.r T5_3.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3464
  | decide +kernel

theorem ok_root_3_8_3_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.r.r T5_3.l.r suffix3464 = some suffix3464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.r.r T5_3.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3464
  | decide +kernel

theorem ok_root_3_8_3_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.r.l T5_3.l.l suffix3464 = some suffix3465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.r.l T5_3.l.l ([1025796863553059418] ++ tail) = some tail from by
      intro tail
      rfl) suffix3465
  | decide +kernel

theorem ok_root_3_8_3_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.r.l T5_3.l.r suffix3465 = some suffix3466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.r.l T5_3.l.r ([8803161936024334] ++ tail) = some tail from by
      intro tail
      rfl) suffix3466
  | decide +kernel

theorem ok_root_3_8_3_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.r.r T5_3.l.l suffix3466 = some suffix3467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.r.r T5_3.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3467
  | decide +kernel

theorem ok_root_3_8_3_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.r.r T5_3.l.r suffix3467 = some suffix3468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.r.r T5_3.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3468
  | decide +kernel

theorem ok_root_3_8_3_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.r.l T5_3.l.l suffix3468 = some suffix3500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.r.l T5_3.l.l ([0, 479, 479, 21, 479, 479, 479, 889727329243242222, 479, 21, 479, 21, 479, 479, 21, 479, 169380601806725118, 479, 142341489216118782, 7427185494429374, 479, 479, 718309660729286622, 479, 7716744278777582, 479, 21, 21, 223599178650189822, 479, 21, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix3500
  | decide +kernel

theorem ok_root_3_8_3_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.r.l T5_3.l.r suffix3500 = some suffix3533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.r.l T5_3.l.r ([0, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix3533
  | decide +kernel

theorem ok_root_3_8_3_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.r.r T5_3.l.l suffix3533 = some suffix3534 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.r.r T5_3.l.l ([7348060108242494] ++ tail) = some tail from by
      intro tail
      rfl) suffix3534
  | decide +kernel

theorem ok_root_3_8_3_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.r.r T5_3.l.r suffix3534 = some suffix3535 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.r.r T5_3.l.r ([7506586362432582] ++ tail) = some tail from by
      intro tail
      rfl) suffix3535
  | decide +kernel

theorem ok_root_3_8_3_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.r.l T5_3.l.l suffix3535 = some suffix3568 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.r.l T5_3.l.l ([0, 479, 479, 1623356603136744838, 479, 811, 479, 811, 1866120343739964718, 811, 479, 1200527982280580590, 479, 811, 479, 811, 811, 811, 479, 1559990064077872694, 479, 811, 479, 811, 1811580937272565286, 811, 479, 1060644290092342974, 479, 811, 479, 811, 811] ++ tail) = some tail from by
      intro tail
      rfl) suffix3568
  | decide +kernel

theorem ok_root_3_8_3_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.r.l T5_3.l.r suffix3568 = some suffix3601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.r.l T5_3.l.r ([0, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix3601
  | decide +kernel

theorem ok_root_3_8_3_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.r.r T5_3.l.l suffix3601 = some suffix3602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.r.r T5_3.l.l ([835289172691394006] ++ tail) = some tail from by
      intro tail
      rfl) suffix3602
  | decide +kernel

theorem ok_root_3_8_3_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.r.r T5_3.l.r suffix3602 = some suffix3603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.r.r T5_3.l.r ([7023462972525798] ++ tail) = some tail from by
      intro tail
      rfl) suffix3603
  | decide +kernel

theorem ok_root_3_8_3_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_8.r.l T5_3.l.l suffix3603 = some suffix3604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_8.r.l T5_3.l.l ([7949531682933862] ++ tail) = some tail from by
      intro tail
      rfl) suffix3604
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_00
