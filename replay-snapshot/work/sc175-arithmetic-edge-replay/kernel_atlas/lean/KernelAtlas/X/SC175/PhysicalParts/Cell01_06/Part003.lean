import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_06.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_5_4_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.l T3_2.r.r T4_5.r.r T5_4.r.r suffix4258 = some suffix4283 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.l T3_2.r.r T4_5.r.r T5_4.r.r ([0, 539, 21, 539, 119, 6738493144980458, 119, 21, 171, 171, 539, 539, 119, 171, 539, 539, 119, 539, 539, 539, 539, 539, 539, 539, 539] ++ tail) = some tail from by
      intro tail
      rfl) suffix4283
  | decide +kernel

theorem ok_root_2_5_4_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.r T3_2.r.l T4_5.r.l T5_4.r.l suffix4283 = some suffix4301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.r T3_2.r.l T4_5.r.l T5_4.r.l ([0, 539, 171, 539, 539, 171, 171, 539, 171, 539, 171, 171, 171, 171, 171, 539, 539, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix4301
  | decide +kernel

theorem ok_root_2_5_4_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.r T3_2.r.l T4_5.r.l T5_4.r.r suffix4301 = some suffix4311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.r T3_2.r.l T4_5.r.l T5_4.r.r ([0, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix4311
  | decide +kernel

theorem ok_root_2_5_4_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.r T3_2.r.l T4_5.r.r T5_4.r.l suffix4311 = some suffix4334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.r T3_2.r.l T4_5.r.r T5_4.r.l ([0, 539, 539, 539, 539, 539, 171, 539, 539, 539, 539, 539, 171, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539] ++ tail) = some tail from by
      intro tail
      rfl) suffix4334
  | decide +kernel

theorem ok_root_2_5_4_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.r T3_2.r.l T4_5.r.r T5_4.r.r suffix4334 = some suffix4350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.r T3_2.r.l T4_5.r.r T5_4.r.r ([0, 539, 539, 171, 171, 539, 171, 171, 171, 171, 171, 171, 539, 539, 171, 539] ++ tail) = some tail from by
      intro tail
      rfl) suffix4350
  | decide +kernel

theorem ok_root_2_5_4_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.r T3_2.r.r T4_5.r.l T5_4.r.l suffix4350 = some suffix4383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.r T3_2.r.r T4_5.r.l T5_4.r.l ([0, 171, 171, 171, 171, 171, 171, 119, 171, 171, 171, 171, 171, 171, 171, 171, 171, 539, 171, 539, 171, 539, 171, 539, 171, 539, 171, 539, 171, 539, 171, 539, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix4383
  | decide +kernel

theorem ok_root_2_5_4_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.r T3_2.r.r T4_5.r.l T5_4.r.r suffix4383 = some suffix4414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.r T3_2.r.r T4_5.r.l T5_4.r.r ([0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix4414
  | decide +kernel

theorem ok_root_2_5_4_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.r T3_2.r.r T4_5.r.r T5_4.r.l suffix4414 = some suffix4447 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.r T3_2.r.r T4_5.r.r T5_4.r.l ([0, 539, 171, 539, 539, 119, 119, 119, 171, 171, 171, 539, 171, 171, 171, 539, 171, 539, 539, 539, 539, 119, 171, 539, 539, 539, 171, 539, 539, 539, 171, 539, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix4447
  | decide +kernel

theorem ok_root_2_5_4_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.r T3_2.r.r T4_5.r.r T5_4.r.r suffix4447 = some suffix4480 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.r T3_2.r.r T4_5.r.r T5_4.r.r ([0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 539, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix4480
  | decide +kernel

theorem ok_root_2_5_4_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.l T3_2.r.l T4_5.r.l T5_4.r.l suffix4480 = some suffix4480 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.l T3_2.r.l T4_5.r.l T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4480
  | decide +kernel

theorem ok_root_2_5_4_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.l T3_2.r.l T4_5.r.l T5_4.r.r suffix4480 = some suffix4480 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.l T3_2.r.l T4_5.r.l T5_4.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4480
  | decide +kernel

theorem ok_root_2_5_4_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.l T3_2.r.l T4_5.r.r T5_4.r.l suffix4480 = some suffix4481 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.l T3_2.r.l T4_5.r.r T5_4.r.l ([5966725998628310] ++ tail) = some tail from by
      intro tail
      rfl) suffix4481
  | decide +kernel

theorem ok_root_2_5_4_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.l T3_2.r.l T4_5.r.r T5_4.r.r suffix4481 = some suffix4481 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.l T3_2.r.l T4_5.r.r T5_4.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4481
  | decide +kernel

theorem ok_root_2_5_4_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.l T3_2.r.r T4_5.r.l T5_4.r.l suffix4481 = some suffix4482 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.l T3_2.r.r T4_5.r.l T5_4.r.l ([896311144981680126] ++ tail) = some tail from by
      intro tail
      rfl) suffix4482
  | decide +kernel

theorem ok_root_2_5_4_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.l T3_2.r.r T4_5.r.l T5_4.r.r suffix4482 = some suffix4483 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.l T3_2.r.r T4_5.r.l T5_4.r.r ([13860017856393214] ++ tail) = some tail from by
      intro tail
      rfl) suffix4483
  | decide +kernel

theorem ok_root_2_5_4_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.l T3_2.r.r T4_5.r.r T5_4.r.l suffix4483 = some suffix4484 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.l T3_2.r.r T4_5.r.r T5_4.r.l ([5408156895211374] ++ tail) = some tail from by
      intro tail
      rfl) suffix4484
  | decide +kernel

theorem ok_root_2_5_4_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.l T3_2.r.r T4_5.r.r T5_4.r.r suffix4484 = some suffix4485 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.l T3_2.r.r T4_5.r.r T5_4.r.r ([6036295963634918] ++ tail) = some tail from by
      intro tail
      rfl) suffix4485
  | decide +kernel

theorem ok_root_2_5_4_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.r T3_2.r.l T4_5.r.l T5_4.r.l suffix4485 = some suffix4485 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.r T3_2.r.l T4_5.r.l T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4485
  | decide +kernel

theorem ok_root_2_5_4_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.r T3_2.r.l T4_5.r.l T5_4.r.r suffix4485 = some suffix4485 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.r T3_2.r.l T4_5.r.l T5_4.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4485
  | decide +kernel

theorem ok_root_2_5_4_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.r T3_2.r.l T4_5.r.r T5_4.r.l suffix4485 = some suffix4486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.r T3_2.r.l T4_5.r.r T5_4.r.l ([896462555478761318] ++ tail) = some tail from by
      intro tail
      rfl) suffix4486
  | decide +kernel

theorem ok_root_2_5_4_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.r T3_2.r.l T4_5.r.r T5_4.r.r suffix4486 = some suffix4487 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.r T3_2.r.l T4_5.r.r T5_4.r.r ([5478500553133350] ++ tail) = some tail from by
      intro tail
      rfl) suffix4487
  | decide +kernel

theorem ok_root_2_5_4_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.r T3_2.r.r T4_5.r.l T5_4.r.l suffix4487 = some suffix4488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.r T3_2.r.r T4_5.r.l T5_4.r.l ([2017619937867046406] ++ tail) = some tail from by
      intro tail
      rfl) suffix4488
  | decide +kernel

theorem ok_root_2_5_4_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.r T3_2.r.r T4_5.r.l T5_4.r.r suffix4488 = some suffix4489 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.r T3_2.r.r T4_5.r.l T5_4.r.r ([1206971429767908958] ++ tail) = some tail from by
      intro tail
      rfl) suffix4489
  | decide +kernel

theorem ok_root_2_5_4_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.r T3_2.r.r T4_5.r.r T5_4.r.l suffix4489 = some suffix4490 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.r T3_2.r.r T4_5.r.r T5_4.r.l ([1342080925546766070] ++ tail) = some tail from by
      intro tail
      rfl) suffix4490
  | decide +kernel

theorem ok_root_2_5_4_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.r T3_2.r.r T4_5.r.r T5_4.r.r suffix4490 = some suffix4491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.r T3_2.r.r T4_5.r.r T5_4.r.r ([4757195289882302] ++ tail) = some tail from by
      intro tail
      rfl) suffix4491
  | decide +kernel

theorem ok_root_2_5_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_6.l T3_2.r T4_5.r T5_4.r suffix4106 = some suffix4491 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.r T2_6.l T3_2.r T4_5.r T5_4.r suffix4107 = some suffix4491
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4480)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4283)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4165)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4136)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4129)
            · exact ok_root_2_5_4_b23_b0
            · exact ok_root_2_5_4_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4158)
            · exact ok_root_2_5_4_b23_b2
            · exact ok_root_2_5_4_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4225)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4198)
            · exact ok_root_2_5_4_b23_b4
            · exact ok_root_2_5_4_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4258)
            · exact ok_root_2_5_4_b23_b6
            · exact ok_root_2_5_4_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4350)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4301)
            · exact ok_root_2_5_4_b23_b8
            · exact ok_root_2_5_4_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4334)
            · exact ok_root_2_5_4_b23_b10
            · exact ok_root_2_5_4_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4383)
            · exact ok_root_2_5_4_b23_b12
            · exact ok_root_2_5_4_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4447)
            · exact ok_root_2_5_4_b23_b14
            · exact ok_root_2_5_4_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4485)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4481)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4480)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4480)
            · exact ok_root_2_5_4_b23_b16
            · exact ok_root_2_5_4_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4481)
            · exact ok_root_2_5_4_b23_b18
            · exact ok_root_2_5_4_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4483)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4482)
            · exact ok_root_2_5_4_b23_b20
            · exact ok_root_2_5_4_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4484)
            · exact ok_root_2_5_4_b23_b22
            · exact ok_root_2_5_4_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4487)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4485)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4485)
            · exact ok_root_2_5_4_b23_b24
            · exact ok_root_2_5_4_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4486)
            · exact ok_root_2_5_4_b23_b26
            · exact ok_root_2_5_4_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4489)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4488)
            · exact ok_root_2_5_4_b23_b28
            · exact ok_root_2_5_4_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4490)
            · exact ok_root_2_5_4_b23_b30
            · exact ok_root_2_5_4_b23_b31

theorem ok_root_2_5_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_6.r T3_2.l T4_5.l T5_4.l suffix4491 = some suffix4491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_6.r T3_2.l T4_5.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4491
  | decide +kernel

theorem ok_root_2_5_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_6.r T3_2.l T4_5.l T5_4.r suffix4491 = some suffix4491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_6.r T3_2.l T4_5.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4491
  | decide +kernel

theorem ok_root_2_5_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_6.r T3_2.l T4_5.r T5_4.l suffix4491 = some suffix4491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_6.r T3_2.l T4_5.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4491
  | decide +kernel

theorem ok_root_2_5_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_6.r T3_2.l T4_5.r T5_4.r suffix4491 = some suffix4492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_6.r T3_2.l T4_5.r T5_4.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4492
  | decide +kernel

theorem ok_root_2_5_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_6.r T3_2.r T4_5.l T5_4.l suffix4492 = some suffix4493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_6.r T3_2.r T4_5.l T5_4.l ([3189809361090255578] ++ tail) = some tail from by
      intro tail
      rfl) suffix4493
  | decide +kernel

theorem ok_root_2_5_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_6.r T3_2.r T4_5.l T5_4.r suffix4493 = some suffix4496 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_6.r T3_2.r T4_5.l T5_4.r ([0, 3134512628383529990, 2621101721376697306] ++ tail) = some tail from by
      intro tail
      rfl) suffix4496
  | decide +kernel

theorem ok_root_2_5_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_6.r T3_2.r T4_5.r T5_4.l suffix4496 = some suffix4500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_6.r T3_2.r T4_5.r T5_4.l ([0, 5, 3396601569372805754, 3415148474629363962] ++ tail) = some tail from by
      intro tail
      rfl) suffix4500
  | decide +kernel

theorem ok_root_2_5_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_6.r T3_2.r T4_5.r T5_4.r suffix4500 = some suffix4607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_6.r T3_2.r T4_5.r T5_4.r ([0, 3198425400711584354, 0, 171, 171, 1429615804147852606, 0, 171, 171, 171, 171, 3305869818858576706, 0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 0, 171, 171, 539, 171, 171, 171, 539, 171, 171, 171, 171, 171, 171, 539, 171, 539, 171, 539, 171, 539, 171, 539, 171, 171, 171, 0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 3608147486574647690, 3526326105478977914, 3680807930401134474, 2005408053956498018, 2828268179988806822, 2179749344256904342, 2801528722639821786, 0, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix4607
  | decide +kernel

theorem ok_root_2_5_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_6.v).add T3_2.v).add T4_5.v).add T5_4.v) T1_1 T2_6 T3_2 T4_5 T5_4 suffix106 = some suffix4607 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_6 T3_2 T4_5 T5_4 suffix107 = some suffix4607
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3936)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3326)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix735)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix323)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix218)
            · exact ok_root_2_5_4_b0
            · exact ok_root_2_5_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix513)
            · exact ok_root_2_5_4_b2
            · exact ok_root_2_5_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1633)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1061)
            · exact ok_root_2_5_4_b4
            · exact ok_root_2_5_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2286)
            · exact ok_root_2_5_4_b6
            · exact ok_root_2_5_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3342)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3332)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3328)
            · exact ok_root_2_5_4_b8
            · exact ok_root_2_5_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3334)
            · exact ok_root_2_5_4_b10
            · exact ok_root_2_5_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3506)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3349)
            · exact ok_root_2_5_4_b12
            · exact ok_root_2_5_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3515)
            · exact ok_root_2_5_4_b14
            · exact ok_root_2_5_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4491)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3949)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3938)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3937)
            · exact ok_root_2_5_4_b16
            · exact ok_root_2_5_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3944)
            · exact ok_root_2_5_4_b18
            · exact ok_root_2_5_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3964)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3956)
            · exact ok_root_2_5_4_b20
            · exact ok_root_2_5_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4106)
            · exact ok_root_2_5_4_b22
            · exact ok_root_2_5_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4492)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4491)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4491)
            · exact ok_root_2_5_4_b24
            · exact ok_root_2_5_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4491)
            · exact ok_root_2_5_4_b26
            · exact ok_root_2_5_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4496)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4493)
            · exact ok_root_2_5_4_b28
            · exact ok_root_2_5_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4500)
            · exact ok_root_2_5_4_b30
            · exact ok_root_2_5_4_b31

theorem ok_root_2_5_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_5.l.v) T1_1.l T2_6.l T3_2.l T4_5.l T5_5.l suffix4608 = some suffix4609 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_5.l.v) T1_1.l T2_6.l T3_2.l T4_5.l T5_5.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4609
  | decide +kernel

theorem ok_root_2_5_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_5.r.v) T1_1.l T2_6.l T3_2.l T4_5.l T5_5.r suffix4609 = some suffix4609 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_5.r.v) T1_1.l T2_6.l T3_2.l T4_5.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4609
  | decide +kernel

theorem ok_root_2_5_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_5.l.v) T1_1.l T2_6.l T3_2.l T4_5.r T5_5.l suffix4609 = some suffix4611 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_5.l.v) T1_1.l T2_6.l T3_2.l T4_5.r T5_5.l ([0, 1089506080116707358] ++ tail) = some tail from by
      intro tail
      rfl) suffix4611
  | decide +kernel

theorem ok_root_2_5_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_5.r.v) T1_1.l T2_6.l T3_2.l T4_5.r T5_5.r suffix4611 = some suffix4611 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_5.r.v) T1_1.l T2_6.l T3_2.l T4_5.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4611
  | decide +kernel

theorem ok_root_2_5_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.r.v).add T4_5.l.v).add T5_5.l.v) T1_1.l T2_6.l T3_2.r T4_5.l T5_5.l suffix4611 = some suffix4621 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.r.v).add T4_5.l.v).add T5_5.l.v) T1_1.l T2_6.l T3_2.r T4_5.l T5_5.l ([0, 1200649112978233522, 13, 1479731552256776426, 1803973133807408794, 2235553437941754090, 2010927610266187538, 816831594440735690, 1190278915397847682, 1415164090211281626] ++ tail) = some tail from by
      intro tail
      rfl) suffix4621
  | decide +kernel

theorem ok_root_2_5_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.r.v).add T4_5.l.v).add T5_5.r.v) T1_1.l T2_6.l T3_2.r T4_5.l T5_5.r suffix4621 = some suffix4621 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.r.v).add T4_5.l.v).add T5_5.r.v) T1_1.l T2_6.l T3_2.r T4_5.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4621
  | decide +kernel

theorem ok_root_2_5_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.r.v).add T4_5.r.v).add T5_5.l.v) T1_1.l T2_6.l T3_2.r T4_5.r T5_5.l suffix4621 = some suffix4777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.r.v).add T4_5.r.v).add T5_5.l.v) T1_1.l T2_6.l T3_2.r T4_5.r T5_5.l ([0, 548449601460270722, 422886223275619362, 980588457275201298, 765071687761786034, 1291763442759012838, 1355237341731106822, 0, 171, 926664189148132930, 171, 1017097113206519018, 171, 1007728922269316698, 171, 1098161854909248770, 171, 1165513359185933490, 171, 1292045500479959822, 171, 1246560508702618834, 171, 1364094246826537782, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 1336355235987002498, 0, 1301466484903506518, 1535724484931907998, 1391556026595013246, 1193072007495807926, 1625796451625611726, 171, 1427540860588781942, 1, 171, 1499598411601539494, 2094171173556785286, 1, 171, 791846977817015626, 1071739168188527270, 171, 171, 171, 990357470993970174, 171, 171, 171, 1211315538081345974, 171, 171, 171, 171, 1183818423960859118, 7081377987672530, 7680246052157330, 6931363479304850, 7688737118877690, 0, 171, 171, 171, 171, 171, 171, 0, 171, 575868151896470666, 171, 171, 171, 171, 171, 171, 0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 457300088251684802, 0, 171, 171, 171, 557607243931973026, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 349944545284191546] ++ tail) = some tail from by
      intro tail
      rfl) suffix4777
  | decide +kernel

theorem ok_root_2_5_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.r.v).add T4_5.r.v).add T5_5.r.v) T1_1.l T2_6.l T3_2.r T4_5.r T5_5.r suffix4777 = some suffix4777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.r.v).add T4_5.r.v).add T5_5.r.v) T1_1.l T2_6.l T3_2.r T4_5.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4777
  | decide +kernel

theorem ok_root_2_5_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.l.v).add T5_5.l.v) T1_1.l T2_6.r T3_2.l T4_5.l T5_5.l suffix4777 = some suffix4777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.l.v).add T5_5.l.v) T1_1.l T2_6.r T3_2.l T4_5.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4777
  | decide +kernel

theorem ok_root_2_5_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.l.v).add T5_5.r.v) T1_1.l T2_6.r T3_2.l T4_5.l T5_5.r suffix4777 = some suffix4777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.l.v).add T5_5.r.v) T1_1.l T2_6.r T3_2.l T4_5.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4777
  | decide +kernel

theorem ok_root_2_5_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.r.v).add T5_5.l.v) T1_1.l T2_6.r T3_2.l T4_5.r T5_5.l suffix4777 = some suffix4778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.r.v).add T5_5.l.v) T1_1.l T2_6.r T3_2.l T4_5.r T5_5.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4778
  | decide +kernel

theorem ok_root_2_5_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.r.v).add T5_5.r.v) T1_1.l T2_6.r T3_2.l T4_5.r T5_5.r suffix4778 = some suffix4778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.r.v).add T5_5.r.v) T1_1.l T2_6.r T3_2.l T4_5.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4778
  | decide +kernel

theorem ok_root_2_5_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.r.v).add T4_5.l.v).add T5_5.l.v) T1_1.l T2_6.r T3_2.r T4_5.l T5_5.l suffix4778 = some suffix4791 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.r.v).add T4_5.l.v).add T5_5.l.v) T1_1.l T2_6.r T3_2.r T4_5.l T5_5.l ([0, 2956692638031758094, 3009706553237587778, 3073425408141108126, 2209253119805912154, 3725581737810044250, 4104504415750914270, 0, 171, 171, 171, 171, 3261025709863683834] ++ tail) = some tail from by
      intro tail
      rfl) suffix4791
  | decide +kernel

theorem ok_root_2_5_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.r.v).add T4_5.l.v).add T5_5.r.v) T1_1.l T2_6.r T3_2.r T4_5.l T5_5.r suffix4791 = some suffix4791 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.r.v).add T4_5.l.v).add T5_5.r.v) T1_1.l T2_6.r T3_2.r T4_5.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4791
  | decide +kernel

theorem ok_root_2_5_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.r.v).add T4_5.r.v).add T5_5.l.v) T1_1.l T2_6.r T3_2.r T4_5.r T5_5.l suffix4791 = some suffix4943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.r.v).add T4_5.r.v).add T5_5.l.v) T1_1.l T2_6.r T3_2.r T4_5.r T5_5.l ([0, 0, 171, 171, 171, 171, 171, 171, 2498466281945686022, 0, 171, 1526065263689069142, 171, 1, 171, 1607094829609644694, 171, 171, 171, 171, 171, 2183749379360034822, 171, 1, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 2038996071899516934, 0, 171, 171, 1, 1, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 2066216770543685638, 3398592411614429190, 3492974438194864134, 1, 1, 0, 171, 171, 0, 171, 171, 171, 171, 0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 1200033679481214074, 0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 998471945798283406, 0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 2379678552207376742, 0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 2281567685423579142] ++ tail) = some tail from by
      intro tail
      rfl) suffix4943
  | decide +kernel

theorem ok_root_2_5_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.r.v).add T4_5.r.v).add T5_5.r.v) T1_1.l T2_6.r T3_2.r T4_5.r T5_5.r suffix4943 = some suffix4944 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.r.v).add T4_5.r.v).add T5_5.r.v) T1_1.l T2_6.r T3_2.r T4_5.r T5_5.r ([2101502350126632966] ++ tail) = some tail from by
      intro tail
      rfl) suffix4944
  | decide +kernel

theorem ok_root_2_5_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_5.l.v) T1_1.r T2_6.l T3_2.l T4_5.l T5_5.l suffix4944 = some suffix4944 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_5.l.v) T1_1.r T2_6.l T3_2.l T4_5.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4944
  | decide +kernel

theorem ok_root_2_5_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_5.r.v) T1_1.r T2_6.l T3_2.l T4_5.l T5_5.r suffix4944 = some suffix4944 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_5.r.v) T1_1.r T2_6.l T3_2.l T4_5.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4944
  | decide +kernel

theorem ok_root_2_5_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_5.l.v) T1_1.r T2_6.l T3_2.l T4_5.r T5_5.l suffix4944 = some suffix4944 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_5.l.v) T1_1.r T2_6.l T3_2.l T4_5.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4944
  | decide +kernel

theorem ok_root_2_5_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_5.r.v) T1_1.r T2_6.l T3_2.l T4_5.r T5_5.r suffix4944 = some suffix4944 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_5.r.v) T1_1.r T2_6.l T3_2.l T4_5.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4944
  | decide +kernel

theorem ok_root_2_5_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.r.v).add T4_5.l.v).add T5_5.l.v) T1_1.r T2_6.l T3_2.r T4_5.l T5_5.l suffix4944 = some suffix4945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.r.v).add T4_5.l.v).add T5_5.l.v) T1_1.r T2_6.l T3_2.r T4_5.l T5_5.l ([698643947579051118] ++ tail) = some tail from by
      intro tail
      rfl) suffix4945
  | decide +kernel

theorem ok_root_2_5_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.r.v).add T4_5.l.v).add T5_5.r.v) T1_1.r T2_6.l T3_2.r T4_5.l T5_5.r suffix4945 = some suffix4945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.r.v).add T4_5.l.v).add T5_5.r.v) T1_1.r T2_6.l T3_2.r T4_5.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4945
  | decide +kernel

theorem ok_root_2_5_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.r.v).add T4_5.r.v).add T5_5.l.v) T1_1.r T2_6.l T3_2.r T4_5.r T5_5.l suffix4945 = some suffix4974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.r.v).add T4_5.r.v).add T5_5.l.v) T1_1.r T2_6.l T3_2.r T4_5.r T5_5.l ([0, 6087797583969438, 6853628190349914, 5582362208340998, 326900363307079074, 248345566083349686, 0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 6800637307738306, 5745905100532750] ++ tail) = some tail from by
      intro tail
      rfl) suffix4974
  | decide +kernel

theorem ok_root_2_5_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.r.v).add T4_5.r.v).add T5_5.r.v) T1_1.r T2_6.l T3_2.r T4_5.r T5_5.r suffix4974 = some suffix4974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.r.v).add T4_5.r.v).add T5_5.r.v) T1_1.r T2_6.l T3_2.r T4_5.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4974
  | decide +kernel

theorem ok_root_2_5_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_5.l.v).add T5_5.l.v) T1_1.r T2_6.r T3_2.l T4_5.l T5_5.l suffix4974 = some suffix4974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_5.l.v).add T5_5.l.v) T1_1.r T2_6.r T3_2.l T4_5.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4974
  | decide +kernel

theorem ok_root_2_5_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_5.l.v).add T5_5.r.v) T1_1.r T2_6.r T3_2.l T4_5.l T5_5.r suffix4974 = some suffix4974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_5.l.v).add T5_5.r.v) T1_1.r T2_6.r T3_2.l T4_5.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4974
  | decide +kernel

theorem ok_root_2_5_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_5.r.v).add T5_5.l.v) T1_1.r T2_6.r T3_2.l T4_5.r T5_5.l suffix4974 = some suffix4974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_5.r.v).add T5_5.l.v) T1_1.r T2_6.r T3_2.l T4_5.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4974
  | decide +kernel

theorem ok_root_2_5_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_5.r.v).add T5_5.r.v) T1_1.r T2_6.r T3_2.l T4_5.r T5_5.r suffix4974 = some suffix4974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_5.r.v).add T5_5.r.v) T1_1.r T2_6.r T3_2.l T4_5.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4974
  | decide +kernel

theorem ok_root_2_5_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_5.l.v).add T5_5.l.v) T1_1.r T2_6.r T3_2.r T4_5.l T5_5.l suffix4974 = some suffix4975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_5.l.v).add T5_5.l.v) T1_1.r T2_6.r T3_2.r T4_5.l T5_5.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4975
  | decide +kernel

theorem ok_root_2_5_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_5.l.v).add T5_5.r.v) T1_1.r T2_6.r T3_2.r T4_5.l T5_5.r suffix4975 = some suffix4975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_5.l.v).add T5_5.r.v) T1_1.r T2_6.r T3_2.r T4_5.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4975
  | decide +kernel

theorem ok_root_2_5_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_5.r.v).add T5_5.l.v) T1_1.r T2_6.r T3_2.r T4_5.r T5_5.l suffix4975 = some suffix5013 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_5.r.v).add T5_5.l.v) T1_1.r T2_6.r T3_2.r T4_5.r T5_5.l ([0, 465518177928406298, 0, 171, 171, 171, 171, 171, 171, 0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 6343352928507418, 2702166652586666114, 0, 171, 171, 171, 171, 328769846515149878] ++ tail) = some tail from by
      intro tail
      rfl) suffix5013
  | decide +kernel

theorem ok_root_2_5_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_5.r.v).add T5_5.r.v) T1_1.r T2_6.r T3_2.r T4_5.r T5_5.r suffix5013 = some suffix5013 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_5.r.v).add T5_5.r.v) T1_1.r T2_6.r T3_2.r T4_5.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5013
  | decide +kernel

theorem ok_root_2_5_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_6.v).add T3_2.v).add T4_5.v).add T5_5.v) T1_1 T2_6 T3_2 T4_5 T5_5 suffix4607 = some suffix5013 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_6 T3_2 T4_5 T5_5 suffix4608 = some suffix5013
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4944)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4777)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4611)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4609)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4609)
            · exact ok_root_2_5_5_b0
            · exact ok_root_2_5_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4611)
            · exact ok_root_2_5_5_b2
            · exact ok_root_2_5_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4621)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4621)
            · exact ok_root_2_5_5_b4
            · exact ok_root_2_5_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4777)
            · exact ok_root_2_5_5_b6
            · exact ok_root_2_5_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4778)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4777)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4777)
            · exact ok_root_2_5_5_b8
            · exact ok_root_2_5_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4778)
            · exact ok_root_2_5_5_b10
            · exact ok_root_2_5_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4791)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4791)
            · exact ok_root_2_5_5_b12
            · exact ok_root_2_5_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4943)
            · exact ok_root_2_5_5_b14
            · exact ok_root_2_5_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4974)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4944)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4944)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4944)
            · exact ok_root_2_5_5_b16
            · exact ok_root_2_5_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4944)
            · exact ok_root_2_5_5_b18
            · exact ok_root_2_5_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4945)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4945)
            · exact ok_root_2_5_5_b20
            · exact ok_root_2_5_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4974)
            · exact ok_root_2_5_5_b22
            · exact ok_root_2_5_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4974)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4974)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4974)
            · exact ok_root_2_5_5_b24
            · exact ok_root_2_5_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4974)
            · exact ok_root_2_5_5_b26
            · exact ok_root_2_5_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4975)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4975)
            · exact ok_root_2_5_5_b28
            · exact ok_root_2_5_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5013)
            · exact ok_root_2_5_5_b30
            · exact ok_root_2_5_5_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_06
