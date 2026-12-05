import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell05_04.Part003

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_2_2_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.l T3_7.r.l T4_2.l.l T5_2.r.l suffix5583 = some suffix5616 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.l T3_7.r.l T4_2.l.l T5_2.r.l ([0, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 195, 519, 519, 519, 519, 519, 519, 519, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix5616
  | decide +kernel

theorem ok_root_7_2_2_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.l T3_7.r.l T4_2.l.l T5_2.r.r suffix5616 = some suffix5649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.l T3_7.r.l T4_2.l.l T5_2.r.r ([0, 519, 395, 519, 519, 519, 519, 195, 519, 519, 395, 519, 395, 519, 519, 519, 519, 519, 395, 195, 395, 519, 395, 195, 195, 519, 395, 519, 395, 519, 395, 519, 395] ++ tail) = some tail from by
      intro tail
      rfl) suffix5649
  | decide +kernel

theorem ok_root_7_2_2_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.l T3_7.r.l T4_2.l.r T5_2.r.l suffix5649 = some suffix5682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.l T3_7.r.l T4_2.l.r T5_2.r.l ([0, 519, 195, 519, 195, 519, 195, 195, 195, 519, 519, 13, 519, 519, 519, 13, 519, 519, 195, 195, 195, 195, 195, 195, 195, 519, 519, 3888682362626913986, 519, 519, 519, 3655110909227959246, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix5682
  | decide +kernel

theorem ok_root_7_2_2_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.l T3_7.r.l T4_2.l.r T5_2.r.r suffix5682 = some suffix5715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.l T3_7.r.l T4_2.l.r T5_2.r.r ([0, 195, 195, 195, 195, 195, 195, 195, 195, 519, 519, 519, 519, 519, 519, 519, 519, 195, 195, 195, 195, 195, 195, 195, 195, 519, 395, 519, 519, 519, 519, 195, 195] ++ tail) = some tail from by
      intro tail
      rfl) suffix5715
  | decide +kernel

theorem ok_root_7_2_2_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.l T3_7.r.r T4_2.l.l T5_2.r.l suffix5715 = some suffix5716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.l T3_7.r.r T4_2.l.l T5_2.r.l ([2948868649855459334] ++ tail) = some tail from by
      intro tail
      rfl) suffix5716
  | decide +kernel

theorem ok_root_7_2_2_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.l T3_7.r.r T4_2.l.l T5_2.r.r suffix5716 = some suffix5749 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.l T3_7.r.r T4_2.l.l T5_2.r.r ([0, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 195, 195, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix5749
  | decide +kernel

theorem ok_root_7_2_2_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.l T3_7.r.r T4_2.l.r T5_2.r.l suffix5749 = some suffix5750 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.l T3_7.r.r T4_2.l.r T5_2.r.l ([3075021769311633782] ++ tail) = some tail from by
      intro tail
      rfl) suffix5750
  | decide +kernel

theorem ok_root_7_2_2_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.l T3_7.r.r T4_2.l.r T5_2.r.r suffix5750 = some suffix5783 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.l T3_7.r.r T4_2.l.r T5_2.r.r ([0, 195, 195, 195, 195, 195, 195, 195, 195, 519, 519, 519, 519, 519, 519, 519, 519, 195, 195, 195, 195, 195, 195, 195, 195, 519, 519, 195, 195, 519, 519, 195, 195] ++ tail) = some tail from by
      intro tail
      rfl) suffix5783
  | decide +kernel

theorem ok_root_7_2_2_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.r T3_7.r.l T4_2.l.l T5_2.r.l suffix5783 = some suffix5784 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.r T3_7.r.l T4_2.l.l T5_2.r.l ([3654574347117770218] ++ tail) = some tail from by
      intro tail
      rfl) suffix5784
  | decide +kernel

theorem ok_root_7_2_2_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.r T3_7.r.l T4_2.l.l T5_2.r.r suffix5784 = some suffix5816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.r T3_7.r.l T4_2.l.l T5_2.r.r ([0, 519, 395, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 395, 519, 395, 519, 395, 519, 395, 519, 395, 519, 395, 519, 519, 519, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix5816
  | decide +kernel

theorem ok_root_7_2_2_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.r T3_7.r.l T4_2.l.r T5_2.r.l suffix5816 = some suffix5817 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.r T3_7.r.l T4_2.l.r T5_2.r.l ([3474615079992850210] ++ tail) = some tail from by
      intro tail
      rfl) suffix5817
  | decide +kernel

theorem ok_root_7_2_2_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.r T3_7.r.l T4_2.l.r T5_2.r.r suffix5817 = some suffix5850 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.r T3_7.r.l T4_2.l.r T5_2.r.r ([0, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 13, 519, 519, 519, 519, 519, 519, 395, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix5850
  | decide +kernel

theorem ok_root_7_2_2_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.r T3_7.r.r T4_2.l.l T5_2.r.l suffix5850 = some suffix5851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.r T3_7.r.r T4_2.l.l T5_2.r.l ([3380919098076528910] ++ tail) = some tail from by
      intro tail
      rfl) suffix5851
  | decide +kernel

theorem ok_root_7_2_2_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.r T3_7.r.r T4_2.l.l T5_2.r.r suffix5851 = some suffix5852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.r T3_7.r.r T4_2.l.l T5_2.r.r ([2984791842260574214] ++ tail) = some tail from by
      intro tail
      rfl) suffix5852
  | decide +kernel

theorem ok_root_7_2_2_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.r T3_7.r.r T4_2.l.r T5_2.r.l suffix5852 = some suffix5853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.r T3_7.r.r T4_2.l.r T5_2.r.l ([3299731159305159502] ++ tail) = some tail from by
      intro tail
      rfl) suffix5853
  | decide +kernel

theorem ok_root_7_2_2_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.r T3_7.r.r T4_2.l.r T5_2.r.r suffix5853 = some suffix5854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.r T3_7.r.r T4_2.l.r T5_2.r.r ([3092904226392261094] ++ tail) = some tail from by
      intro tail
      rfl) suffix5854
  | decide +kernel

theorem ok_root_7_2_2_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.l T3_7.r.l T4_2.l.l T5_2.r.l suffix5854 = some suffix5887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.l T3_7.r.l T4_2.l.l T5_2.r.l ([0, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 867, 519, 867, 519, 867, 519, 867, 519, 867, 519, 3916592366784540702, 519, 867, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix5887
  | decide +kernel

theorem ok_root_7_2_2_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.l T3_7.r.l T4_2.l.l T5_2.r.r suffix5887 = some suffix5920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.l T3_7.r.l T4_2.l.l T5_2.r.r ([0, 519, 395, 519, 395, 519, 395, 195, 195, 395, 395, 519, 395, 519, 395, 519, 395, 519, 395, 519, 395, 519, 395, 519, 395, 519, 395, 519, 395, 519, 395, 519, 395] ++ tail) = some tail from by
      intro tail
      rfl) suffix5920
  | decide +kernel

theorem ok_root_7_2_2_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.l T3_7.r.l T4_2.l.r T5_2.r.l suffix5920 = some suffix5953 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.l T3_7.r.l T4_2.l.r T5_2.r.l ([0, 519, 195, 867, 195, 519, 195, 195, 195, 519, 519, 867, 519, 519, 519, 3718222876721034006, 519, 867, 519, 867, 195, 867, 195, 867, 195, 867, 519, 867, 867, 867, 519, 867, 867] ++ tail) = some tail from by
      intro tail
      rfl) suffix5953
  | decide +kernel

theorem ok_root_7_2_2_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.l T3_7.r.l T4_2.l.r T5_2.r.r suffix5953 = some suffix5986 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.l T3_7.r.l T4_2.l.r T5_2.r.r ([0, 195, 195, 195, 195, 195, 195, 195, 195, 519, 395, 519, 519, 519, 395, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 519, 395, 519, 519, 519, 395, 195, 195] ++ tail) = some tail from by
      intro tail
      rfl) suffix5986
  | decide +kernel

theorem ok_root_7_2_2_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.l T3_7.r.r T4_2.l.l T5_2.r.l suffix5986 = some suffix6014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.l T3_7.r.r T4_2.l.l T5_2.r.l ([0, 519, 519, 519, 519, 2939738786351169542, 519, 2966786695135363078, 519, 519, 519, 519, 519, 519, 519, 3110774356866244614, 519, 3155836629800189958, 519, 1, 1, 2912708469836808198, 2732661400704081926, 519, 3362940365063258118, 519, 1, 2921759597966778374] ++ tail) = some tail from by
      intro tail
      rfl) suffix6014
  | decide +kernel

theorem ok_root_7_2_2_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.l T3_7.r.r T4_2.l.l T5_2.r.r suffix6014 = some suffix6047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.l T3_7.r.r T4_2.l.l T5_2.r.r ([0, 519, 519, 195, 195, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 1271, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix6047
  | decide +kernel

theorem ok_root_7_2_2_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.l T3_7.r.r T4_2.l.r T5_2.r.l suffix6047 = some suffix6077 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.l T3_7.r.r T4_2.l.r T5_2.r.l ([0, 3272982653156548614, 195, 195, 195, 2984818608580182022, 195, 3002850513426677766, 195, 3520609937416577030, 519, 3538615453942071374, 519, 3164909585113292806, 519, 3029916014287953926, 3200898902734143494, 195, 3245952362403594246, 195, 2939747591117914118, 2759709313783242758, 2957779513144279046, 195, 3417001015389134854, 519, 3484581252100227078, 867, 2948798702068023302, 2984844996834074630] ++ tail) = some tail from by
      intro tail
      rfl) suffix6077
  | decide +kernel

theorem ok_root_7_2_2_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.l T3_7.r.r T4_2.l.r T5_2.r.r suffix6077 = some suffix6110 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.l T3_7.r.r T4_2.l.r T5_2.r.r ([0, 195, 195, 195, 195, 195, 195, 195, 195, 519, 195, 195, 195, 519, 519, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 519, 519, 195, 195, 519, 519, 195, 195] ++ tail) = some tail from by
      intro tail
      rfl) suffix6110
  | decide +kernel

theorem ok_root_7_2_2_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.r T3_7.r.l T4_2.l.l T5_2.r.l suffix6110 = some suffix6111 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.r T3_7.r.l T4_2.l.l T5_2.r.l ([4123159814630585006] ++ tail) = some tail from by
      intro tail
      rfl) suffix6111
  | decide +kernel

theorem ok_root_7_2_2_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.r T3_7.r.l T4_2.l.l T5_2.r.r suffix6111 = some suffix6144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.r T3_7.r.l T4_2.l.l T5_2.r.r ([0, 519, 395, 519, 395, 519, 395, 519, 395, 519, 395, 519, 395, 519, 395, 519, 395, 519, 395, 519, 395, 519, 395, 519, 395, 4203776006776673458, 395, 519, 395, 519, 395, 519, 395] ++ tail) = some tail from by
      intro tail
      rfl) suffix6144
  | decide +kernel

theorem ok_root_7_2_2_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.r T3_7.r.l T4_2.l.r T5_2.r.l suffix6144 = some suffix6145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.r T3_7.r.l T4_2.l.r T5_2.r.l ([3817046981347505418] ++ tail) = some tail from by
      intro tail
      rfl) suffix6145
  | decide +kernel

theorem ok_root_7_2_2_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.r T3_7.r.l T4_2.l.r T5_2.r.r suffix6145 = some suffix6178 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.r T3_7.r.l T4_2.l.r T5_2.r.r ([0, 519, 395, 519, 519, 519, 395, 519, 519, 519, 395, 867, 519, 519, 395, 519, 519, 519, 395, 867, 395, 519, 395, 519, 519, 867, 395, 867, 867, 519, 395, 867, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix6178
  | decide +kernel

theorem ok_root_7_2_2_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.r T3_7.r.r T4_2.l.l T5_2.r.l suffix6178 = some suffix6179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.r T3_7.r.r T4_2.l.l T5_2.r.l ([3317878143564103686] ++ tail) = some tail from by
      intro tail
      rfl) suffix6179
  | decide +kernel

theorem ok_root_7_2_2_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.r T3_7.r.r T4_2.l.l T5_2.r.r suffix6179 = some suffix6180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.r T3_7.r.r T4_2.l.l T5_2.r.r ([2957625834563198982] ++ tail) = some tail from by
      intro tail
      rfl) suffix6180
  | decide +kernel

theorem ok_root_7_2_2_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.r T3_7.r.r T4_2.l.r T5_2.r.l suffix6180 = some suffix6181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.r T3_7.r.r T4_2.l.r T5_2.r.l ([3565738206675361862] ++ tail) = some tail from by
      intro tail
      rfl) suffix6181
  | decide +kernel

theorem ok_root_7_2_2_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.r T3_7.r.r T4_2.l.r T5_2.r.r suffix6181 = some suffix6182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.r T3_7.r.r T4_2.l.r T5_2.r.r ([3201070263330922502] ++ tail) = some tail from by
      intro tail
      rfl) suffix6182
  | decide +kernel

theorem ok_root_7_2_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.r.v).add T4_2.l.v).add T5_2.r.v) T1_5.l T2_4.r T3_7.r T4_2.l T5_2.r suffix5582 = some suffix6182 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_4.r T3_7.r T4_2.l T5_2.r suffix5583 = some suffix6182
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5854)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5783)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5715)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5649)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5616)
            · exact ok_root_7_2_2_b13_b0
            · exact ok_root_7_2_2_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5682)
            · exact ok_root_7_2_2_b13_b2
            · exact ok_root_7_2_2_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5749)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5716)
            · exact ok_root_7_2_2_b13_b4
            · exact ok_root_7_2_2_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5750)
            · exact ok_root_7_2_2_b13_b6
            · exact ok_root_7_2_2_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5850)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5816)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5784)
            · exact ok_root_7_2_2_b13_b8
            · exact ok_root_7_2_2_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5817)
            · exact ok_root_7_2_2_b13_b10
            · exact ok_root_7_2_2_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5852)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5851)
            · exact ok_root_7_2_2_b13_b12
            · exact ok_root_7_2_2_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5853)
            · exact ok_root_7_2_2_b13_b14
            · exact ok_root_7_2_2_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6110)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5986)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5920)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5887)
            · exact ok_root_7_2_2_b13_b16
            · exact ok_root_7_2_2_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5953)
            · exact ok_root_7_2_2_b13_b18
            · exact ok_root_7_2_2_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6047)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6014)
            · exact ok_root_7_2_2_b13_b20
            · exact ok_root_7_2_2_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6077)
            · exact ok_root_7_2_2_b13_b22
            · exact ok_root_7_2_2_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6178)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6144)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6111)
            · exact ok_root_7_2_2_b13_b24
            · exact ok_root_7_2_2_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6145)
            · exact ok_root_7_2_2_b13_b26
            · exact ok_root_7_2_2_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6180)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6179)
            · exact ok_root_7_2_2_b13_b28
            · exact ok_root_7_2_2_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6181)
            · exact ok_root_7_2_2_b13_b30
            · exact ok_root_7_2_2_b13_b31

theorem ok_root_7_2_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.r.v).add T4_2.r.v).add T5_2.l.v) T1_5.l T2_4.r T3_7.r T4_2.r T5_2.l suffix6182 = some suffix6187 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.r.v).add T4_2.r.v).add T5_2.l.v) T1_5.l T2_4.r T3_7.r T4_2.r T5_2.l ([0, 3389248997094664194, 13, 3736166905781560938, 3520689016157053374] ++ tail) = some tail from by
      intro tail
      rfl) suffix6187
  | decide +kernel

theorem ok_root_7_2_2_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.l T3_7.r.l T4_2.r.l T5_2.r.l suffix6188 = some suffix6217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.l T3_7.r.l T4_2.r.l T5_2.r.l ([0, 13, 195, 13, 13, 13, 195, 13, 195, 13, 13, 13, 13, 13, 13, 3861678356956379002, 195, 13, 195, 195, 195, 13, 195, 13, 3807652753681110850, 13, 13, 3547121275236172798, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix6217
  | decide +kernel

theorem ok_root_7_2_2_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.l T3_7.r.l T4_2.r.l T5_2.r.r suffix6217 = some suffix6250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.l T3_7.r.l T4_2.r.l T5_2.r.r ([0, 195, 195, 195, 195, 195, 195, 195, 195, 1031, 1031, 1031, 1031, 1031, 519, 1031, 1031, 195, 195, 195, 195, 195, 195, 195, 195, 1031, 519, 1031, 1031, 195, 195, 195, 195] ++ tail) = some tail from by
      intro tail
      rfl) suffix6250
  | decide +kernel

theorem ok_root_7_2_2_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.l T3_7.r.l T4_2.r.r T5_2.r.l suffix6250 = some suffix6251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.l T3_7.r.l T4_2.r.r T5_2.r.l ([3155211350136359218] ++ tail) = some tail from by
      intro tail
      rfl) suffix6251
  | decide +kernel

theorem ok_root_7_2_2_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.l T3_7.r.l T4_2.r.r T5_2.r.r suffix6251 = some suffix6275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.l T3_7.r.l T4_2.r.r T5_2.r.r ([0, 3416006711875291538, 1031, 3046922648746871674, 13, 195, 13, 1031, 13, 13, 1031, 13, 1031, 195, 1031, 195, 195, 1031, 13, 1031, 1031, 13, 1031, 1031] ++ tail) = some tail from by
      intro tail
      rfl) suffix6275
  | decide +kernel

theorem ok_root_7_2_2_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.l T3_7.r.r T4_2.r.l T5_2.r.l suffix6275 = some suffix6276 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.l T3_7.r.r T4_2.r.l T5_2.r.l ([3038803856061817822] ++ tail) = some tail from by
      intro tail
      rfl) suffix6276
  | decide +kernel

theorem ok_root_7_2_2_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.l T3_7.r.r T4_2.r.l T5_2.r.r suffix6276 = some suffix6308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.l T3_7.r.r T4_2.r.l T5_2.r.r ([0, 195, 195, 195, 195, 195, 195, 195, 195, 13, 195, 13, 1031, 13, 2579960732202475526, 13, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195] ++ tail) = some tail from by
      intro tail
      rfl) suffix6308
  | decide +kernel

theorem ok_root_7_2_2_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.l T3_7.r.r T4_2.r.r T5_2.r.l suffix6308 = some suffix6309 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.l T3_7.r.r T4_2.r.r T5_2.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix6309
  | decide +kernel

theorem ok_root_7_2_2_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.l T3_7.r.r T4_2.r.r T5_2.r.r suffix6309 = some suffix6310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.l T3_7.r.r T4_2.r.r T5_2.r.r ([2678792963024168242] ++ tail) = some tail from by
      intro tail
      rfl) suffix6310
  | decide +kernel

theorem ok_root_7_2_2_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.r T3_7.r.l T4_2.r.l T5_2.r.l suffix6310 = some suffix6311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.r T3_7.r.l T4_2.r.l T5_2.r.l ([3362139438526040058] ++ tail) = some tail from by
      intro tail
      rfl) suffix6311
  | decide +kernel

theorem ok_root_7_2_2_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.r T3_7.r.l T4_2.r.l T5_2.r.r suffix6311 = some suffix6338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.r T3_7.r.l T4_2.r.l T5_2.r.r ([0, 13, 1031, 13, 1031, 13, 1031, 1031, 13, 13, 13, 13, 1031, 1031, 13, 1031, 3529071692279161922, 519, 13, 1031, 13, 1031, 13, 1031, 13, 1031, 1031] ++ tail) = some tail from by
      intro tail
      rfl) suffix6338
  | decide +kernel

theorem ok_root_7_2_2_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.r T3_7.r.l T4_2.r.r T5_2.r.l suffix6338 = some suffix6339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.r T3_7.r.l T4_2.r.r T5_2.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix6339
  | decide +kernel

theorem ok_root_7_2_2_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.r T3_7.r.l T4_2.r.r T5_2.r.r suffix6339 = some suffix6340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.r T3_7.r.l T4_2.r.r T5_2.r.r ([3173137787866548498] ++ tail) = some tail from by
      intro tail
      rfl) suffix6340
  | decide +kernel

theorem ok_root_7_2_2_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.r T3_7.r.r T4_2.r.l T5_2.r.l suffix6340 = some suffix6341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.r T3_7.r.r T4_2.r.l T5_2.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix6341
  | decide +kernel

theorem ok_root_7_2_2_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.r T3_7.r.r T4_2.r.l T5_2.r.r suffix6341 = some suffix6342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.r T3_7.r.r T4_2.r.l T5_2.r.r ([3056721497522897970] ++ tail) = some tail from by
      intro tail
      rfl) suffix6342
  | decide +kernel

theorem ok_root_7_2_2_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.r T3_7.r.r T4_2.r.r T5_2.r.l suffix6342 = some suffix6342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.r.r T3_7.r.r T4_2.r.r T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6342
  | decide +kernel

theorem ok_root_7_2_2_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.r T3_7.r.r T4_2.r.r T5_2.r.r suffix6342 = some suffix6343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.r.r T3_7.r.r T4_2.r.r T5_2.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix6343
  | decide +kernel

theorem ok_root_7_2_2_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.l T3_7.r.l T4_2.r.l T5_2.r.l suffix6343 = some suffix6366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.l T3_7.r.l T4_2.r.l T5_2.r.l ([0, 867, 195, 195, 195, 195, 195, 3933753543230740170, 867, 3861722337421481818, 3691166094542734254, 867, 3592174863687500798, 867, 195, 867, 867, 195, 195, 867, 867, 867, 867] ++ tail) = some tail from by
      intro tail
      rfl) suffix6366
  | decide +kernel

theorem ok_root_7_2_2_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.l T3_7.r.l T4_2.r.l T5_2.r.r suffix6366 = some suffix6399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.l T3_7.r.l T4_2.r.l T5_2.r.r ([0, 195, 195, 195, 195, 195, 195, 195, 195, 867, 195, 867, 867, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 867, 867, 867, 867, 195, 195, 195, 195] ++ tail) = some tail from by
      intro tail
      rfl) suffix6399
  | decide +kernel

theorem ok_root_7_2_2_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.l T3_7.r.l T4_2.r.r T5_2.r.l suffix6399 = some suffix6400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.l T3_7.r.l T4_2.r.r T5_2.r.l ([3484123656406697978] ++ tail) = some tail from by
      intro tail
      rfl) suffix6400
  | decide +kernel

theorem ok_root_7_2_2_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.l T3_7.r.l T4_2.r.r T5_2.r.r suffix6400 = some suffix6421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.l T3_7.r.l T4_2.r.r T5_2.r.r ([0, 195, 195, 195, 195, 195, 3771711917499922458, 1031, 1031, 3461702415964431418, 195, 1031, 3882099331579304366, 195, 195, 195, 867, 867, 3556348376925324182, 195, 1031] ++ tail) = some tail from by
      intro tail
      rfl) suffix6421
  | decide +kernel

theorem ok_root_7_2_2_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.l T3_7.r.r T4_2.r.l T5_2.r.l suffix6421 = some suffix6422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.l T3_7.r.r T4_2.r.l T5_2.r.l ([3363419271272456366] ++ tail) = some tail from by
      intro tail
      rfl) suffix6422
  | decide +kernel

theorem ok_root_7_2_2_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.l T3_7.r.r T4_2.r.l T5_2.r.r suffix6422 = some suffix6455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.l T3_7.r.r T4_2.r.l T5_2.r.r ([0, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195] ++ tail) = some tail from by
      intro tail
      rfl) suffix6455
  | decide +kernel

theorem ok_root_7_2_2_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.l T3_7.r.r T4_2.r.r T5_2.r.l suffix6455 = some suffix6456 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.l T3_7.r.r T4_2.r.r T5_2.r.l ([3255068997143765886] ++ tail) = some tail from by
      intro tail
      rfl) suffix6456
  | decide +kernel

theorem ok_root_7_2_2_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.l T3_7.r.r T4_2.r.r T5_2.r.r suffix6456 = some suffix6469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.l T3_7.r.r T4_2.r.r T5_2.r.r ([0, 195, 195, 195, 195, 195, 1031, 195, 195, 195, 195, 195, 195] ++ tail) = some tail from by
      intro tail
      rfl) suffix6469
  | decide +kernel

theorem ok_root_7_2_2_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.r T3_7.r.l T4_2.r.l T5_2.r.l suffix6469 = some suffix6470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.r T3_7.r.l T4_2.r.l T5_2.r.l ([3618967762563344010] ++ tail) = some tail from by
      intro tail
      rfl) suffix6470
  | decide +kernel

theorem ok_root_7_2_2_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.r T3_7.r.l T4_2.r.l T5_2.r.r suffix6470 = some suffix6503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.r T3_7.r.l T4_2.r.l T5_2.r.r ([0, 867, 867, 3816686341181355850, 867, 867, 519, 3565118081484129338, 1031, 3834639167048193778, 867, 13, 1031, 13, 1031, 13, 1031, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867] ++ tail) = some tail from by
      intro tail
      rfl) suffix6503
  | decide +kernel

theorem ok_root_7_2_2_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.r T3_7.r.l T4_2.r.r T5_2.r.l suffix6503 = some suffix6504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.r T3_7.r.l T4_2.r.r T5_2.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix6504
  | decide +kernel

theorem ok_root_7_2_2_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.r T3_7.r.l T4_2.r.r T5_2.r.r suffix6504 = some suffix6505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.r T3_7.r.l T4_2.r.r T5_2.r.r ([3443494502971934682] ++ tail) = some tail from by
      intro tail
      rfl) suffix6505
  | decide +kernel

theorem ok_root_7_2_2_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.r T3_7.r.r T4_2.r.l T5_2.r.l suffix6505 = some suffix6506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.r T3_7.r.r T4_2.r.l T5_2.r.l ([3443978288826524350] ++ tail) = some tail from by
      intro tail
      rfl) suffix6506
  | decide +kernel

theorem ok_root_7_2_2_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.r T3_7.r.r T4_2.r.l T5_2.r.r suffix6506 = some suffix6507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.r T3_7.r.r T4_2.r.l T5_2.r.r ([3327240940613411190] ++ tail) = some tail from by
      intro tail
      rfl) suffix6507
  | decide +kernel

theorem ok_root_7_2_2_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.r T3_7.r.r T4_2.r.r T5_2.r.l suffix6507 = some suffix6508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.r.r T3_7.r.r T4_2.r.r T5_2.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix6508
  | decide +kernel

theorem ok_root_7_2_2_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.r T3_7.r.r T4_2.r.r T5_2.r.r suffix6508 = some suffix6509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.r.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.r.r T3_7.r.r T4_2.r.r T5_2.r.r ([3236962239640765438] ++ tail) = some tail from by
      intro tail
      rfl) suffix6509
  | decide +kernel

theorem ok_root_7_2_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_7.r.v).add T4_2.r.v).add T5_2.r.v) T1_5.l T2_4.r T3_7.r T4_2.r T5_2.r suffix6187 = some suffix6509 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_4.r T3_7.r T4_2.r T5_2.r suffix6188 = some suffix6509
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6343)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6310)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6275)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6250)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6217)
            · exact ok_root_7_2_2_b15_b0
            · exact ok_root_7_2_2_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6251)
            · exact ok_root_7_2_2_b15_b2
            · exact ok_root_7_2_2_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6308)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6276)
            · exact ok_root_7_2_2_b15_b4
            · exact ok_root_7_2_2_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6309)
            · exact ok_root_7_2_2_b15_b6
            · exact ok_root_7_2_2_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6340)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6338)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6311)
            · exact ok_root_7_2_2_b15_b8
            · exact ok_root_7_2_2_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6339)
            · exact ok_root_7_2_2_b15_b10
            · exact ok_root_7_2_2_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6341)
            · exact ok_root_7_2_2_b15_b12
            · exact ok_root_7_2_2_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6342)
            · exact ok_root_7_2_2_b15_b14
            · exact ok_root_7_2_2_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6469)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6421)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6399)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6366)
            · exact ok_root_7_2_2_b15_b16
            · exact ok_root_7_2_2_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6400)
            · exact ok_root_7_2_2_b15_b18
            · exact ok_root_7_2_2_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6455)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6422)
            · exact ok_root_7_2_2_b15_b20
            · exact ok_root_7_2_2_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6456)
            · exact ok_root_7_2_2_b15_b22
            · exact ok_root_7_2_2_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6505)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6503)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6470)
            · exact ok_root_7_2_2_b15_b24
            · exact ok_root_7_2_2_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6504)
            · exact ok_root_7_2_2_b15_b26
            · exact ok_root_7_2_2_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6507)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6506)
            · exact ok_root_7_2_2_b15_b28
            · exact ok_root_7_2_2_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6508)
            · exact ok_root_7_2_2_b15_b30
            · exact ok_root_7_2_2_b15_b31

theorem ok_root_7_2_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.l.v).add T4_2.l.v).add T5_2.l.v) T1_5.r T2_4.l T3_7.l T4_2.l T5_2.l suffix6509 = some suffix6512 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_7.l.v).add T4_2.l.v).add T5_2.l.v) T1_5.r T2_4.l T3_7.l T4_2.l T5_2.l ([0, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix6512
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_04
