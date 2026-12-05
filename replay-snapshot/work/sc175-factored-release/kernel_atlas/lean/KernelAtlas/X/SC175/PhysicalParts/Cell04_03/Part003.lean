import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_03.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_1_10_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.l.r T4_1.r.r T5_10.r.l suffix4880 = some suffix4913 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.l.r T4_1.r.r T5_10.r.l ([0, 647, 647, 1343, 455, 647, 647, 647, 647, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 647, 1343, 647, 647, 647, 647, 647, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343] ++ tail) = some tail from by
      intro tail
      rfl) suffix4913
  | decide +kernel

theorem ok_root_10_1_10_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.l.r T4_1.r.r T5_10.r.r suffix4913 = some suffix4946 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.l.r T4_1.r.r T5_10.r.r ([0, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 647, 455, 455, 455, 647, 455, 455, 455, 1343, 455, 455, 455, 647, 455, 455, 455] ++ tail) = some tail from by
      intro tail
      rfl) suffix4946
  | decide +kernel

theorem ok_root_10_1_10_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.l.l T4_1.r.l T5_10.r.l suffix4946 = some suffix4966 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.l.l T4_1.r.l T5_10.r.l ([0, 1343, 1343, 1343, 647, 647, 647, 1343, 627, 1343, 1343, 627, 1343, 647, 1343, 1343, 627, 1343, 627, 1343] ++ tail) = some tail from by
      intro tail
      rfl) suffix4966
  | decide +kernel

theorem ok_root_10_1_10_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.l.l T4_1.r.l T5_10.r.r suffix4966 = some suffix4999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.l.l T4_1.r.l T5_10.r.r ([0, 1343, 7189943528233362, 1343, 7172334246213978, 467, 467, 647, 647, 627, 627, 1343, 627, 467, 467, 627, 627, 1343, 7260329351641490, 1343, 7242720078010706, 1343, 627, 1343, 1343, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix4999
  | decide +kernel

theorem ok_root_10_1_10_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.l.l T4_1.r.r T5_10.r.l suffix4999 = some suffix5009 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.l.l T4_1.r.r T5_10.r.l ([0, 1343, 647, 647, 647, 1343, 1343, 647, 647, 1343] ++ tail) = some tail from by
      intro tail
      rfl) suffix5009
  | decide +kernel

theorem ok_root_10_1_10_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.l.l T4_1.r.r T5_10.r.r suffix5009 = some suffix5032 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.l.l T4_1.r.r T5_10.r.r ([0, 647, 7163529647143202, 647, 647, 647, 647, 1343, 1343, 1343, 6926138537801746, 647, 647, 647, 647, 647, 647, 1343, 1343, 1343, 1343, 1343, 1343] ++ tail) = some tail from by
      intro tail
      rfl) suffix5032
  | decide +kernel

theorem ok_root_10_1_10_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.l.r T4_1.r.l T5_10.r.l suffix5032 = some suffix5065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.l.r T4_1.r.l T5_10.r.l ([0, 647, 467, 647, 647, 467, 467, 647, 647, 1343, 467, 647, 647, 467, 467, 647, 647, 1343, 467, 1343, 647, 1343, 467, 1343, 647, 1343, 467, 1343, 1343, 1343, 467, 1343, 647] ++ tail) = some tail from by
      intro tail
      rfl) suffix5065
  | decide +kernel

theorem ok_root_10_1_10_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.l.r T4_1.r.l T5_10.r.r suffix5065 = some suffix5098 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.l.r T4_1.r.l T5_10.r.r ([0, 467, 467, 647, 647, 467, 467, 467, 467, 467, 467, 647, 467, 467, 467, 467, 467, 467, 467, 647, 647, 467, 467, 467, 467, 467, 467, 627, 627, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix5098
  | decide +kernel

theorem ok_root_10_1_10_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.l.r T4_1.r.r T5_10.r.l suffix5098 = some suffix5122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.l.r T4_1.r.r T5_10.r.l ([0, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 1343, 647, 647, 1343, 647, 647] ++ tail) = some tail from by
      intro tail
      rfl) suffix5122
  | decide +kernel

theorem ok_root_10_1_10_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.l.r T4_1.r.r T5_10.r.r suffix5122 = some suffix5155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.l.r T4_1.r.r T5_10.r.r ([0, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647] ++ tail) = some tail from by
      intro tail
      rfl) suffix5155
  | decide +kernel

theorem ok_root_10_1_10_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.l.l T4_1.r.l T5_10.r.l suffix5155 = some suffix5179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.l.l T4_1.r.l T5_10.r.l ([0, 1343, 627, 1343, 1343, 1343, 627, 1343, 627, 627, 627, 1343, 627, 1343, 627, 627, 627, 1343, 627, 1343, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix5179
  | decide +kernel

theorem ok_root_10_1_10_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.l.l T4_1.r.l T5_10.r.r suffix5179 = some suffix5212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.l.l T4_1.r.l T5_10.r.r ([0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix5212
  | decide +kernel

theorem ok_root_10_1_10_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.l.l T4_1.r.r T5_10.r.l suffix5212 = some suffix5213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.l.l T4_1.r.r T5_10.r.l ([807617677315412054] ++ tail) = some tail from by
      intro tail
      rfl) suffix5213
  | decide +kernel

theorem ok_root_10_1_10_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.l.l T4_1.r.r T5_10.r.r suffix5213 = some suffix5244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.l.l T4_1.r.r T5_10.r.r ([0, 1343, 1343, 1343, 1511, 1343, 627, 1343, 1343, 1343, 627, 1343, 1131, 627, 627, 1343, 1343, 1343, 627, 6715221518857906, 627, 627, 1343, 1343, 627, 627, 6407538995795266, 627, 627, 1343, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix5244
  | decide +kernel

theorem ok_root_10_1_10_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.l.r T4_1.r.l T5_10.r.l suffix5244 = some suffix5277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.l.r T4_1.r.l T5_10.r.l ([0, 1343, 467, 1343, 1343, 1343, 467, 1343, 647, 1343, 627, 1343, 627, 1343, 467, 1343, 1343, 1343, 627, 1343, 627, 1343, 467, 1343, 1343, 1343, 627, 1343, 627, 1343, 627, 1343, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix5277
  | decide +kernel

theorem ok_root_10_1_10_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.l.r T4_1.r.l T5_10.r.r suffix5277 = some suffix5310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.l.r T4_1.r.l T5_10.r.r ([0, 467, 467, 627, 627, 467, 467, 467, 467, 467, 467, 627, 627, 467, 467, 627, 467, 467, 467, 627, 627, 467, 467, 467, 467, 627, 467, 627, 627, 467, 467, 627, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix5310
  | decide +kernel

theorem ok_root_10_1_10_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.l.r T4_1.r.r T5_10.r.l suffix5310 = some suffix5338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.l.r T4_1.r.r T5_10.r.l ([0, 1343, 647, 1343, 647, 1343, 647, 1343, 647, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 647, 1343, 1343, 1343, 1343, 1343] ++ tail) = some tail from by
      intro tail
      rfl) suffix5338
  | decide +kernel

theorem ok_root_10_1_10_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.l.r T4_1.r.r T5_10.r.r suffix5338 = some suffix5371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.l.r T4_1.r.r T5_10.r.r ([0, 647, 627, 647, 647, 647, 647, 647, 647, 627, 627, 1343, 1343, 647, 627, 647, 455, 627, 627, 647, 647, 647, 627, 647, 647, 627, 627, 1343, 627, 627, 627, 1343, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix5371
  | decide +kernel

theorem ok_root_10_1_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_10.r.v) T1_4.r T2_3.l T3_10.l T4_1.r T5_10.r suffix4425 = some suffix5371 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_3.l T3_10.l T4_1.r T5_10.r suffix4426 = some suffix5371
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4946)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4686)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4554)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4492)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4459)
            · exact ok_root_10_1_10_b19_b0
            · exact ok_root_10_1_10_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4521)
            · exact ok_root_10_1_10_b19_b2
            · exact ok_root_10_1_10_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4620)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4587)
            · exact ok_root_10_1_10_b19_b4
            · exact ok_root_10_1_10_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4653)
            · exact ok_root_10_1_10_b19_b6
            · exact ok_root_10_1_10_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4814)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4752)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4719)
            · exact ok_root_10_1_10_b19_b8
            · exact ok_root_10_1_10_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4781)
            · exact ok_root_10_1_10_b19_b10
            · exact ok_root_10_1_10_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4880)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4847)
            · exact ok_root_10_1_10_b19_b12
            · exact ok_root_10_1_10_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4913)
            · exact ok_root_10_1_10_b19_b14
            · exact ok_root_10_1_10_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5155)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5032)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4999)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4966)
            · exact ok_root_10_1_10_b19_b16
            · exact ok_root_10_1_10_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5009)
            · exact ok_root_10_1_10_b19_b18
            · exact ok_root_10_1_10_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5098)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5065)
            · exact ok_root_10_1_10_b19_b20
            · exact ok_root_10_1_10_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5122)
            · exact ok_root_10_1_10_b19_b22
            · exact ok_root_10_1_10_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5244)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5212)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5179)
            · exact ok_root_10_1_10_b19_b24
            · exact ok_root_10_1_10_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5213)
            · exact ok_root_10_1_10_b19_b26
            · exact ok_root_10_1_10_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5310)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5277)
            · exact ok_root_10_1_10_b19_b28
            · exact ok_root_10_1_10_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5338)
            · exact ok_root_10_1_10_b19_b30
            · exact ok_root_10_1_10_b19_b31

theorem ok_root_10_1_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_10.l.v) T1_4.r T2_3.l T3_10.r T4_1.l T5_10.l suffix5371 = some suffix5381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_10.l.v) T1_4.r T2_3.l T3_10.r T4_1.l T5_10.l ([0, 3679447504624674826, 4219879391700702986, 4608041424586676354, 17, 3661433175304545714, 4300944424991753890, 4607655341302953330, 17, 4201865311119967142] ++ tail) = some tail from by
      intro tail
      rfl) suffix5381
  | decide +kernel

theorem ok_root_10_1_10_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.l.l T5_10.r.l suffix5382 = some suffix5405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.l.l T5_10.r.l ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix5405
  | decide +kernel

theorem ok_root_10_1_10_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.l.l T5_10.r.r suffix5405 = some suffix5427 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.l.l T5_10.r.r ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix5427
  | decide +kernel

theorem ok_root_10_1_10_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.l.r T5_10.r.l suffix5427 = some suffix5460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.l.r T5_10.r.l ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix5460
  | decide +kernel

theorem ok_root_10_1_10_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.l.r T5_10.r.r suffix5460 = some suffix5493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.l.r T5_10.r.r ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix5493
  | decide +kernel

theorem ok_root_10_1_10_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.l.l T5_10.r.l suffix5493 = some suffix5494 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.l.l T5_10.r.l ([4608423448334179074] ++ tail) = some tail from by
      intro tail
      rfl) suffix5494
  | decide +kernel

theorem ok_root_10_1_10_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.l.l T5_10.r.r suffix5494 = some suffix5495 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.l.l T5_10.r.r ([4609531119493774598] ++ tail) = some tail from by
      intro tail
      rfl) suffix5495
  | decide +kernel

theorem ok_root_10_1_10_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.l.r T5_10.r.l suffix5495 = some suffix5496 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.l.r T5_10.r.l ([4608898489005644346] ++ tail) = some tail from by
      intro tail
      rfl) suffix5496
  | decide +kernel

theorem ok_root_10_1_10_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.l.r T5_10.r.r suffix5496 = some suffix5497 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.l.r T5_10.r.r ([4609821485295680566] ++ tail) = some tail from by
      intro tail
      rfl) suffix5497
  | decide +kernel

theorem ok_root_10_1_10_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.r.l T4_1.l.l T5_10.r.l suffix5497 = some suffix5507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.r.l T4_1.l.l T5_10.r.l ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix5507
  | decide +kernel

theorem ok_root_10_1_10_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.r.l T4_1.l.l T5_10.r.r suffix5507 = some suffix5525 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.r.l T4_1.l.l T5_10.r.r ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix5525
  | decide +kernel

theorem ok_root_10_1_10_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.r.l T4_1.l.r T5_10.r.l suffix5525 = some suffix5555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.r.l T4_1.l.r T5_10.r.l ([0, 467, 467, 467, 467, 467, 467, 17, 467, 467, 839, 467, 467, 17, 839, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 839, 467, 467, 17, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix5555
  | decide +kernel

theorem ok_root_10_1_10_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.r.l T4_1.l.r T5_10.r.r suffix5555 = some suffix5588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.r.l T4_1.l.r T5_10.r.r ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix5588
  | decide +kernel

theorem ok_root_10_1_10_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.r.r T4_1.l.l T5_10.r.l suffix5588 = some suffix5588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.r.r T4_1.l.l T5_10.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5588
  | decide +kernel

theorem ok_root_10_1_10_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.r.r T4_1.l.l T5_10.r.r suffix5588 = some suffix5589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.r.r T4_1.l.l T5_10.r.r ([4608739489140898610] ++ tail) = some tail from by
      intro tail
      rfl) suffix5589
  | decide +kernel

theorem ok_root_10_1_10_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.r.r T4_1.l.r T5_10.r.l suffix5589 = some suffix5590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.r.r T4_1.l.r T5_10.r.l ([4608164058771445938] ++ tail) = some tail from by
      intro tail
      rfl) suffix5590
  | decide +kernel

theorem ok_root_10_1_10_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.r.r T4_1.l.r T5_10.r.r suffix5590 = some suffix5591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.r.r T4_1.l.r T5_10.r.r ([4609073818119035514] ++ tail) = some tail from by
      intro tail
      rfl) suffix5591
  | decide +kernel

theorem ok_root_10_1_10_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.r.l T4_1.l.l T5_10.r.l suffix5591 = some suffix5611 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.r.l T4_1.l.l T5_10.r.l ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix5611
  | decide +kernel

theorem ok_root_10_1_10_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.r.l T4_1.l.l T5_10.r.r suffix5611 = some suffix5635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.r.l T4_1.l.l T5_10.r.r ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix5635
  | decide +kernel

theorem ok_root_10_1_10_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.r.l T4_1.l.r T5_10.r.l suffix5635 = some suffix5667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.r.l T4_1.l.r T5_10.r.l ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix5667
  | decide +kernel

theorem ok_root_10_1_10_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.r.l T4_1.l.r T5_10.r.r suffix5667 = some suffix5700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.r.l T4_1.l.r T5_10.r.r ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix5700
  | decide +kernel

theorem ok_root_10_1_10_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.r.r T4_1.l.l T5_10.r.l suffix5700 = some suffix5701 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.r.r T4_1.l.l T5_10.r.l ([4608854813013760474] ++ tail) = some tail from by
      intro tail
      rfl) suffix5701
  | decide +kernel

theorem ok_root_10_1_10_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.r.r T4_1.l.l T5_10.r.r suffix5701 = some suffix5702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.r.r T4_1.l.l T5_10.r.r ([4609857047021222850] ++ tail) = some tail from by
      intro tail
      rfl) suffix5702
  | decide +kernel

theorem ok_root_10_1_10_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.r.r T4_1.l.r T5_10.r.l suffix5702 = some suffix5703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.r.r T4_1.l.r T5_10.r.l ([4609233088114022690] ++ tail) = some tail from by
      intro tail
      rfl) suffix5703
  | decide +kernel

theorem ok_root_10_1_10_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.r.r T4_1.l.r T5_10.r.r suffix5703 = some suffix5704 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.r.r T4_1.l.r T5_10.r.r ([4610077026941049594] ++ tail) = some tail from by
      intro tail
      rfl) suffix5704
  | decide +kernel

theorem ok_root_10_1_10_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.r.l T4_1.l.l T5_10.r.l suffix5704 = some suffix5716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.r.l T4_1.l.l T5_10.r.l ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix5716
  | decide +kernel

theorem ok_root_10_1_10_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.r.l T4_1.l.l T5_10.r.r suffix5716 = some suffix5741 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.r.l T4_1.l.l T5_10.r.r ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix5741
  | decide +kernel

theorem ok_root_10_1_10_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.r.l T4_1.l.r T5_10.r.l suffix5741 = some suffix5772 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.r.l T4_1.l.r T5_10.r.l ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 1343, 467, 467, 17, 467, 467, 467, 467, 467, 467, 467, 467, 467, 17, 467, 1343, 467, 467, 21, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix5772
  | decide +kernel

theorem ok_root_10_1_10_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.r.l T4_1.l.r T5_10.r.r suffix5772 = some suffix5805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.r.l T4_1.l.r T5_10.r.r ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix5805
  | decide +kernel

theorem ok_root_10_1_10_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.r.r T4_1.l.l T5_10.r.l suffix5805 = some suffix5806 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.r.r T4_1.l.l T5_10.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5806
  | decide +kernel

theorem ok_root_10_1_10_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.r.r T4_1.l.l T5_10.r.r suffix5806 = some suffix5807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.r.r T4_1.l.l T5_10.r.r ([4609144572882024930] ++ tail) = some tail from by
      intro tail
      rfl) suffix5807
  | decide +kernel

theorem ok_root_10_1_10_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.r.r T4_1.l.r T5_10.r.l suffix5807 = some suffix5808 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.r.r T4_1.l.r T5_10.r.l ([4608564628569069442] ++ tail) = some tail from by
      intro tail
      rfl) suffix5808
  | decide +kernel

theorem ok_root_10_1_10_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.r.r T4_1.l.r T5_10.r.r suffix5808 = some suffix5809 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.r.r T4_1.l.r T5_10.r.r ([4609408524568017210] ++ tail) = some tail from by
      intro tail
      rfl) suffix5809
  | decide +kernel

theorem ok_root_10_1_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_10.r.v) T1_4.r T2_3.l T3_10.r T4_1.l T5_10.r suffix5381 = some suffix5809 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_3.l T3_10.r T4_1.l T5_10.r suffix5382 = some suffix5809
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5591)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5497)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5493)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5427)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5405)
            · exact ok_root_10_1_10_b21_b0
            · exact ok_root_10_1_10_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5460)
            · exact ok_root_10_1_10_b21_b2
            · exact ok_root_10_1_10_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5495)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5494)
            · exact ok_root_10_1_10_b21_b4
            · exact ok_root_10_1_10_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5496)
            · exact ok_root_10_1_10_b21_b6
            · exact ok_root_10_1_10_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5588)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5525)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5507)
            · exact ok_root_10_1_10_b21_b8
            · exact ok_root_10_1_10_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5555)
            · exact ok_root_10_1_10_b21_b10
            · exact ok_root_10_1_10_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5589)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5588)
            · exact ok_root_10_1_10_b21_b12
            · exact ok_root_10_1_10_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5590)
            · exact ok_root_10_1_10_b21_b14
            · exact ok_root_10_1_10_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5704)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5700)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5635)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5611)
            · exact ok_root_10_1_10_b21_b16
            · exact ok_root_10_1_10_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5667)
            · exact ok_root_10_1_10_b21_b18
            · exact ok_root_10_1_10_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5702)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5701)
            · exact ok_root_10_1_10_b21_b20
            · exact ok_root_10_1_10_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5703)
            · exact ok_root_10_1_10_b21_b22
            · exact ok_root_10_1_10_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5805)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5741)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5716)
            · exact ok_root_10_1_10_b21_b24
            · exact ok_root_10_1_10_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5772)
            · exact ok_root_10_1_10_b21_b26
            · exact ok_root_10_1_10_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5807)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5806)
            · exact ok_root_10_1_10_b21_b28
            · exact ok_root_10_1_10_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5808)
            · exact ok_root_10_1_10_b21_b30
            · exact ok_root_10_1_10_b21_b31

theorem ok_root_10_1_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_10.l.v) T1_4.r T2_3.l T3_10.r T4_1.r T5_10.l suffix5809 = some suffix5819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_10.l.v) T1_4.r T2_3.l T3_10.r T4_1.r T5_10.l ([0, 4607760620127991282, 4284411859462788514, 4590647159174469642, 4066933003917681754, 4121644668155614134, 4608442522925233354, 4374923819459024050, 4562593043287274046, 4608337073475613110] ++ tail) = some tail from by
      intro tail
      rfl) suffix5819
  | decide +kernel

theorem ok_root_10_1_10_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.r.l T5_10.r.l suffix5820 = some suffix5853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.r.l T5_10.r.l ([0, 647, 467, 647, 647, 647, 467, 647, 647, 647, 467, 647, 647, 4608634787220379498, 467, 647, 647, 467, 467, 647, 647, 647, 467, 647, 647, 467, 467, 647, 647, 1343, 467, 647, 647] ++ tail) = some tail from by
      intro tail
      rfl) suffix5853
  | decide +kernel

theorem ok_root_10_1_10_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.r.l T5_10.r.r suffix5853 = some suffix5886 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.r.l T5_10.r.r ([0, 467, 467, 647, 647, 467, 467, 647, 647, 467, 467, 647, 467, 467, 467, 647, 647, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix5886
  | decide +kernel

theorem ok_root_10_1_10_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.r.r T5_10.r.l suffix5886 = some suffix5915 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.r.r T5_10.r.l ([0, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647] ++ tail) = some tail from by
      intro tail
      rfl) suffix5915
  | decide +kernel

theorem ok_root_10_1_10_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.r.r T5_10.r.r suffix5915 = some suffix5948 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.r.r T5_10.r.r ([0, 647, 647, 647, 455, 647, 647, 647, 647, 647, 455, 455, 455, 647, 647, 647, 455, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 455, 647, 647, 647, 647] ++ tail) = some tail from by
      intro tail
      rfl) suffix5948
  | decide +kernel

theorem ok_root_10_1_10_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.r.l T5_10.r.l suffix5948 = some suffix5949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.r.l T5_10.r.l ([4483255225133570434] ++ tail) = some tail from by
      intro tail
      rfl) suffix5949
  | decide +kernel

theorem ok_root_10_1_10_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.r.l T5_10.r.r suffix5949 = some suffix5950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.r.l T5_10.r.r ([4447938438573857578] ++ tail) = some tail from by
      intro tail
      rfl) suffix5950
  | decide +kernel

theorem ok_root_10_1_10_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.r.r T5_10.r.l suffix5950 = some suffix5951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.r.r T5_10.r.l ([4195332948368562410] ++ tail) = some tail from by
      intro tail
      rfl) suffix5951
  | decide +kernel

theorem ok_root_10_1_10_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.r.r T5_10.r.r suffix5951 = some suffix5952 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.r.r T5_10.r.r ([4177837136633928258] ++ tail) = some tail from by
      intro tail
      rfl) suffix5952
  | decide +kernel

theorem ok_root_10_1_10_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.r.l T4_1.r.l T5_10.r.l suffix5952 = some suffix5985 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.r.l T4_1.r.l T5_10.r.l ([0, 1343, 467, 1343, 647, 4608217089118508594, 4608704958371002250, 1343, 647, 1343, 839, 1343, 1343, 4472801417615111474, 839, 4545008510874531106, 4608450018012763706, 1343, 467, 1343, 647, 1343, 467, 1343, 647, 1343, 467, 1343, 1343, 1343, 839, 1343, 1343] ++ tail) = some tail from by
      intro tail
      rfl) suffix5985
  | decide +kernel

theorem ok_root_10_1_10_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.r.l T4_1.r.l T5_10.r.r suffix5985 = some suffix6018 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.r.l T4_1.r.l T5_10.r.r ([0, 467, 467, 647, 455, 467, 467, 647, 647, 467, 467, 839, 455, 839, 467, 839, 839, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 839, 467, 467, 467, 839, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix6018
  | decide +kernel

theorem ok_root_10_1_10_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.r.l T4_1.r.r T5_10.r.l suffix6018 = some suffix6051 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.r.l T4_1.r.r T5_10.r.l ([0, 647, 647, 647, 647, 1343, 647, 4608687714295232050, 647, 1343, 1343, 1343, 1343, 4608199617367733522, 4608599568723572282, 4608353557535118610, 4608740323349763634, 647, 647, 647, 647, 1343, 647, 1343, 647, 1343, 1343, 1343, 647, 1343, 1343, 1343, 1343] ++ tail) = some tail from by
      intro tail
      rfl) suffix6051
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_03
