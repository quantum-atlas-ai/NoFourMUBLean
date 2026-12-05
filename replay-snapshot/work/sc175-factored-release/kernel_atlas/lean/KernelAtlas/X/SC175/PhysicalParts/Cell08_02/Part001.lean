import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell08_02.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_4_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_8.r T2_2.l T3_1.r T4_4.l T5_10.l suffix1232 = some suffix1233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_8.r T2_2.l T3_1.r T4_4.l T5_10.l ([2504150925177029190] ++ tail) = some tail from by
      intro tail
      rfl) suffix1233
  | decide +kernel

theorem ok_root_1_4_10_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.l T3_1.r.l T4_4.l.l T5_10.r.l suffix1234 = some suffix1235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.l T3_1.r.l T4_4.l.l T5_10.r.l ([2940858256461268058] ++ tail) = some tail from by
      intro tail
      rfl) suffix1235
  | decide +kernel

theorem ok_root_1_4_10_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.l T3_1.r.l T4_4.l.l T5_10.r.r suffix1235 = some suffix1268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.l T3_1.r.l T4_4.l.l T5_10.r.r ([0, 335, 335, 335, 335, 335, 335, 335, 335, 631, 631, 335, 335, 631, 631, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 631, 335, 335, 17, 631, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix1268
  | decide +kernel

theorem ok_root_1_4_10_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.l T3_1.r.l T4_4.l.r T5_10.r.l suffix1268 = some suffix1291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.l T3_1.r.l T4_4.l.r T5_10.r.l ([0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix1291
  | decide +kernel

theorem ok_root_1_4_10_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.l T3_1.r.l T4_4.l.r T5_10.r.r suffix1291 = some suffix1324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.l T3_1.r.l T4_4.l.r T5_10.r.r ([0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix1324
  | decide +kernel

theorem ok_root_1_4_10_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.l T3_1.r.r T4_4.l.l T5_10.r.l suffix1324 = some suffix1325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.l T3_1.r.r T4_4.l.l T5_10.r.l ([3904627313143510290] ++ tail) = some tail from by
      intro tail
      rfl) suffix1325
  | decide +kernel

theorem ok_root_1_4_10_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.l T3_1.r.r T4_4.l.l T5_10.r.r suffix1325 = some suffix1344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.l T3_1.r.r T4_4.l.l T5_10.r.r ([0, 17, 631, 335, 335, 17, 17, 631, 335, 335, 4140549690292466898, 17, 335, 335, 335, 631, 335, 335, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1344
  | decide +kernel

theorem ok_root_1_4_10_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.l T3_1.r.r T4_4.l.r T5_10.r.l suffix1344 = some suffix1345 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.l T3_1.r.r T4_4.l.r T5_10.r.l ([3725938523702169606] ++ tail) = some tail from by
      intro tail
      rfl) suffix1345
  | decide +kernel

theorem ok_root_1_4_10_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.l T3_1.r.r T4_4.l.r T5_10.r.r suffix1345 = some suffix1369 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.l T3_1.r.r T4_4.l.r T5_10.r.r ([0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix1369
  | decide +kernel

theorem ok_root_1_4_10_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.r T3_1.r.l T4_4.l.l T5_10.r.l suffix1369 = some suffix1370 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.r T3_1.r.l T4_4.l.l T5_10.r.l ([2828612407824221190] ++ tail) = some tail from by
      intro tail
      rfl) suffix1370
  | decide +kernel

theorem ok_root_1_4_10_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.r T3_1.r.l T4_4.l.l T5_10.r.r suffix1370 = some suffix1403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.r T3_1.r.l T4_4.l.l T5_10.r.r ([0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 335, 335, 3440757091418762170, 631, 335, 335, 2413938193152372094, 631, 631, 631, 3508311188833061698, 631, 4463073597077476930, 631] ++ tail) = some tail from by
      intro tail
      rfl) suffix1403
  | decide +kernel

theorem ok_root_1_4_10_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.r T3_1.r.l T4_4.l.r T5_10.r.l suffix1403 = some suffix1404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.r T3_1.r.l T4_4.l.r T5_10.r.l ([2973249976440205318] ++ tail) = some tail from by
      intro tail
      rfl) suffix1404
  | decide +kernel

theorem ok_root_1_4_10_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.r T3_1.r.l T4_4.l.r T5_10.r.r suffix1404 = some suffix1437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.r T3_1.r.l T4_4.l.r T5_10.r.r ([0, 335, 335, 335, 335, 335, 335, 335, 335, 631, 631, 1, 631, 631, 631, 1, 335, 335, 335, 335, 335, 335, 335, 335, 335, 3932376616136339462, 631, 335, 335, 4323850520073764870, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix1437
  | decide +kernel

theorem ok_root_1_4_10_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.r T3_1.r.r T4_4.l.l T5_10.r.l suffix1437 = some suffix1438 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.r T3_1.r.r T4_4.l.l T5_10.r.l ([4246901296939373166] ++ tail) = some tail from by
      intro tail
      rfl) suffix1438
  | decide +kernel

theorem ok_root_1_4_10_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.r T3_1.r.r T4_4.l.l T5_10.r.r suffix1438 = some suffix1449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.r T3_1.r.r T4_4.l.l T5_10.r.r ([0, 631, 631, 631, 631, 631, 4553865430724245034, 631, 17, 4535974271989577090, 631] ++ tail) = some tail from by
      intro tail
      rfl) suffix1449
  | decide +kernel

theorem ok_root_1_4_10_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.r T3_1.r.r T4_4.l.r T5_10.r.l suffix1449 = some suffix1450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.r T3_1.r.r T4_4.l.r T5_10.r.l ([3519134044211212294] ++ tail) = some tail from by
      intro tail
      rfl) suffix1450
  | decide +kernel

theorem ok_root_1_4_10_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.r T3_1.r.r T4_4.l.r T5_10.r.r suffix1450 = some suffix1473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.r T3_1.r.r T4_4.l.r T5_10.r.r ([0, 335, 335, 335, 335, 631, 335, 3925195271792365574, 631, 1, 631, 335, 335, 335, 335, 335, 335, 4428912145379357078, 631, 335, 335, 4158819175491244982, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix1473
  | decide +kernel

theorem ok_root_1_4_10_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.l T3_1.r.l T4_4.l.l T5_10.r.l suffix1473 = some suffix1474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.l T3_1.r.l T4_4.l.l T5_10.r.l ([2639117281957095874] ++ tail) = some tail from by
      intro tail
      rfl) suffix1474
  | decide +kernel

theorem ok_root_1_4_10_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.l T3_1.r.l T4_4.l.l T5_10.r.r suffix1474 = some suffix1499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.l T3_1.r.l T4_4.l.l T5_10.r.r ([0, 335, 335, 335, 335, 335, 335, 335, 17, 675, 335, 335, 17, 335, 335, 675, 335, 335, 335, 17, 675, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix1499
  | decide +kernel

theorem ok_root_1_4_10_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.l T3_1.r.l T4_4.l.r T5_10.r.l suffix1499 = some suffix1517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.l T3_1.r.l T4_4.l.r T5_10.r.l ([0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix1517
  | decide +kernel

theorem ok_root_1_4_10_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.l T3_1.r.l T4_4.l.r T5_10.r.r suffix1517 = some suffix1550 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.l T3_1.r.l T4_4.l.r T5_10.r.r ([0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix1550
  | decide +kernel

theorem ok_root_1_4_10_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.l T3_1.r.r T4_4.l.l T5_10.r.l suffix1550 = some suffix1550 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.l T3_1.r.r T4_4.l.l T5_10.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1550
  | decide +kernel

theorem ok_root_1_4_10_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.l T3_1.r.r T4_4.l.l T5_10.r.r suffix1550 = some suffix1551 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.l T3_1.r.r T4_4.l.l T5_10.r.r ([3904626822795819394] ++ tail) = some tail from by
      intro tail
      rfl) suffix1551
  | decide +kernel

theorem ok_root_1_4_10_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.l T3_1.r.r T4_4.l.r T5_10.r.l suffix1551 = some suffix1552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.l T3_1.r.r T4_4.l.r T5_10.r.l ([4318984240050991902] ++ tail) = some tail from by
      intro tail
      rfl) suffix1552
  | decide +kernel

theorem ok_root_1_4_10_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.l T3_1.r.r T4_4.l.r T5_10.r.r suffix1552 = some suffix1574 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.l T3_1.r.r T4_4.l.r T5_10.r.r ([0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix1574
  | decide +kernel

theorem ok_root_1_4_10_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.r T3_1.r.l T4_4.l.l T5_10.r.l suffix1574 = some suffix1575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.r T3_1.r.l T4_4.l.l T5_10.r.l ([2927348009985804386] ++ tail) = some tail from by
      intro tail
      rfl) suffix1575
  | decide +kernel

theorem ok_root_1_4_10_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.r T3_1.r.l T4_4.l.l T5_10.r.r suffix1575 = some suffix1606 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.r T3_1.r.l T4_4.l.l T5_10.r.r ([0, 2576067083756334710, 631, 335, 335, 17, 3422742555185138998, 335, 335, 2630110373698555446, 2612096009464811246, 2630110665848622278, 631, 17, 3463275037646957822, 3904627457666587226, 631, 17, 2702167589603397438, 2702167658423651894, 2693160450486619886, 17, 17, 335, 17, 2756210853767442206, 2783232546096557558, 899, 17, 17, 3724483472278027414] ++ tail) = some tail from by
      intro tail
      rfl) suffix1606
  | decide +kernel

theorem ok_root_1_4_10_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.r T3_1.r.l T4_4.l.r T5_10.r.l suffix1606 = some suffix1607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.r T3_1.r.l T4_4.l.r T5_10.r.l ([2855730762486620446] ++ tail) = some tail from by
      intro tail
      rfl) suffix1607
  | decide +kernel

theorem ok_root_1_4_10_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.r T3_1.r.l T4_4.l.r T5_10.r.r suffix1607 = some suffix1640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.r T3_1.r.l T4_4.l.r T5_10.r.r ([0, 335, 335, 335, 335, 335, 335, 335, 335, 3679695980105843026, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 2774225656155032646, 899, 335, 335, 4237893443385956794, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix1640
  | decide +kernel

theorem ok_root_1_4_10_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.r T3_1.r.r T4_4.l.l T5_10.r.l suffix1640 = some suffix1641 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.r T3_1.r.r T4_4.l.l T5_10.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1641
  | decide +kernel

theorem ok_root_1_4_10_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.r T3_1.r.r T4_4.l.l T5_10.r.r suffix1641 = some suffix1642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.r T3_1.r.r T4_4.l.l T5_10.r.r ([4156828685069383762] ++ tail) = some tail from by
      intro tail
      rfl) suffix1642
  | decide +kernel

theorem ok_root_1_4_10_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.r T3_1.r.r T4_4.l.r T5_10.r.l suffix1642 = some suffix1643 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.r T3_1.r.r T4_4.l.r T5_10.r.l ([4481501318283784366] ++ tail) = some tail from by
      intro tail
      rfl) suffix1643
  | decide +kernel

theorem ok_root_1_4_10_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.r T3_1.r.r T4_4.l.r T5_10.r.r suffix1643 = some suffix1668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.r T3_1.r.r T4_4.l.r T5_10.r.r ([0, 335, 335, 335, 335, 335, 335, 4536268726432953586, 335, 335, 335, 4428507387174819178, 335, 335, 335, 335, 335, 335, 335, 17, 335, 335, 335, 17, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix1668
  | decide +kernel

theorem ok_root_1_4_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_10.r.v) T1_8.r T2_2.l T3_1.r T4_4.l T5_10.r suffix1233 = some suffix1668 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_2.l T3_1.r T4_4.l T5_10.r suffix1234 = some suffix1668
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1473)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1369)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1324)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1268)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1235)
            · exact ok_root_1_4_10_b21_b0
            · exact ok_root_1_4_10_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1291)
            · exact ok_root_1_4_10_b21_b2
            · exact ok_root_1_4_10_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1344)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1325)
            · exact ok_root_1_4_10_b21_b4
            · exact ok_root_1_4_10_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1345)
            · exact ok_root_1_4_10_b21_b6
            · exact ok_root_1_4_10_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1437)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1403)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1370)
            · exact ok_root_1_4_10_b21_b8
            · exact ok_root_1_4_10_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1404)
            · exact ok_root_1_4_10_b21_b10
            · exact ok_root_1_4_10_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1449)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1438)
            · exact ok_root_1_4_10_b21_b12
            · exact ok_root_1_4_10_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1450)
            · exact ok_root_1_4_10_b21_b14
            · exact ok_root_1_4_10_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1574)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1550)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1499)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1474)
            · exact ok_root_1_4_10_b21_b16
            · exact ok_root_1_4_10_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1517)
            · exact ok_root_1_4_10_b21_b18
            · exact ok_root_1_4_10_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1551)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1550)
            · exact ok_root_1_4_10_b21_b20
            · exact ok_root_1_4_10_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1552)
            · exact ok_root_1_4_10_b21_b22
            · exact ok_root_1_4_10_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1640)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1606)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1575)
            · exact ok_root_1_4_10_b21_b24
            · exact ok_root_1_4_10_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1607)
            · exact ok_root_1_4_10_b21_b26
            · exact ok_root_1_4_10_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1642)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1641)
            · exact ok_root_1_4_10_b21_b28
            · exact ok_root_1_4_10_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1643)
            · exact ok_root_1_4_10_b21_b30
            · exact ok_root_1_4_10_b21_b31

theorem ok_root_1_4_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_8.r T2_2.l T3_1.r T4_4.r T5_10.l suffix1668 = some suffix1669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_8.r T2_2.l T3_1.r T4_4.r T5_10.l ([2064481900619423750] ++ tail) = some tail from by
      intro tail
      rfl) suffix1669
  | decide +kernel

theorem ok_root_1_4_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_8.r T2_2.l T3_1.r T4_4.r T5_10.r suffix1669 = some suffix1909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_8.r T2_2.l T3_1.r T4_4.r T5_10.r ([0, 2020351030304276486, 0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 2047899809609736198, 3425436837692428294, 2290575838076338182, 0, 335, 335, 335, 335, 335, 335, 335, 1, 335, 1, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 2272983188284465158, 1, 3299380582390095878, 1, 0, 335, 335, 335, 335, 335, 335, 335, 335, 0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 1642163105387675654, 0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 3546102255792345094, 0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 3272376057439842310, 0, 335, 335, 335, 335, 1, 335, 335, 335, 335, 1966229283712032774, 1849689284934492166, 335, 335, 0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 2056476669939744774, 0, 335, 335, 335, 335, 335, 335, 335, 335, 1, 335, 335, 335, 335, 335, 335, 335, 335, 335, 723, 335, 335, 335, 335, 3406799002735357958, 0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 3182339820192964614] ++ tail) = some tail from by
      intro tail
      rfl) suffix1909
  | decide +kernel

theorem ok_root_1_4_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_8.r T2_2.r T3_1.l T4_4.l T5_10.l suffix1909 = some suffix1910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_8.r T2_2.r T3_1.l T4_4.l T5_10.l ([2334241193734292046] ++ tail) = some tail from by
      intro tail
      rfl) suffix1910
  | decide +kernel

theorem ok_root_1_4_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_10.r.v) T1_8.r T2_2.r T3_1.l T4_4.l T5_10.r suffix1910 = some suffix1991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_10.r.v) T1_8.r T2_2.r T3_1.l T4_4.l T5_10.r ([0, 13, 1506308937975543906, 1326578369697764450, 1272667115539117466, 2028198729094473146, 4347596516819985278, 1821824795152752990, 0, 881188199668725186, 631, 1, 638605148746249086, 1097519311679378166, 631, 1, 631, 1210135690554487638, 1, 961865964516276090, 899, 728241734332863706, 719243331145848186, 3654006990378893558, 631, 926721175697551630, 890727563008545254, 13, 1060997932851271554, 1, 854386504322290922, 1371675938446365962, 1344671932817700314, 1, 1070889140239126838, 1, 2119299864911147302, 13, 1568972304129276434, 13, 1272262494698411986, 2144768951217358898, 3658163143274931734, 1866289044684080290, 0, 13, 899, 826872324946499330, 899, 3302493122593477310, 899, 2906532597458669794, 899, 13, 899, 13, 899, 1533189797924837330, 899, 1263783061528368102, 899, 13, 899, 13, 899, 3000540841008735302, 899, 2618042736185717426, 899, 13, 899, 13, 899, 13, 899, 1461220164766951258, 899, 13, 2370182028866177074, 2172648168462353214, 2181760920690484330] ++ tail) = some tail from by
      intro tail
      rfl) suffix1991
  | decide +kernel

theorem ok_root_1_4_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_8.r T2_2.r T3_1.l T4_4.r T5_10.l suffix1991 = some suffix1992 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_8.r T2_2.r T3_1.l T4_4.r T5_10.l ([2028910732004868102] ++ tail) = some tail from by
      intro tail
      rfl) suffix1992
  | decide +kernel

theorem ok_root_1_4_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_8.r T2_2.r T3_1.l T4_4.r T5_10.r suffix1992 = some suffix2041 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_8.r T2_2.r T3_1.l T4_4.r T5_10.r ([0, 1106464938375655734, 1034556877927133766, 1, 1768572578287607814, 1, 1, 1024995524271522822, 971066677918504218, 692336082738319958, 1542847908802003062, 0, 584223303343264874, 899, 1, 332606664941498918, 764776298626838534, 899, 1, 1098217733978255366, 1, 719392864786060362, 1, 1, 1, 972003376726880262, 1, 700824311929984730, 899, 467129713010775162, 449141702763459834, 2181558610476679386, 899, 611671512063946766, 566732272830091390, 13, 899, 1, 602316866652206130, 1151307420061913950, 899, 1, 908944108507885574, 1, 1507425355325505542, 1380947020424844198, 1, 1975413272024121350, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2041
  | decide +kernel

theorem ok_root_1_4_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_8.r T2_2.r T3_1.r T4_4.l T5_10.l suffix2041 = some suffix2042 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_8.r T2_2.r T3_1.r T4_4.l T5_10.l ([2919220962180538374] ++ tail) = some tail from by
      intro tail
      rfl) suffix2042
  | decide +kernel

theorem ok_root_1_4_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.r.v) T1_8.r T2_2.r T3_1.r T4_4.l T5_10.r suffix2042 = some suffix2128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.r.v) T1_8.r T2_2.r T3_1.r T4_4.l T5_10.r ([0, 3000188998130860678, 0, 631, 631, 631, 631, 2405836992108062714, 631, 4607232963128292562, 631, 2442085691393656850, 2677305417564053510, 0, 2101750478652637190, 631, 1, 631, 1, 631, 1, 631, 631, 1, 2254152475078090758, 631, 2173895629868949510, 631, 3843621451642236934, 631, 1, 631, 2344329883218968582, 2362406094863949830, 1, 2255030791830224902, 3906786152567582726, 1, 1, 4607690300422885910, 1, 3735623193356013574, 2902713989792301062, 3206571616111117994, 4607692069335192834, 3099549535826477062, 0, 2639988988217091602, 899, 2326464485765595142, 899, 4607848054119134102, 4607959904162882138, 3780781965565038598, 4320024141666414598, 2712306067074639042, 2757293684626859546, 2407590782906064902, 2470702784649715718, 4608015377488572998, 4608067921967436710, 1, 4554510470725222406, 2909333825238977418, 899, 2766133758098007146, 899, 4363994327315880194, 4445058931495819722, 4590150048712487702, 4409384174082686982, 3026427655968115354, 899, 2874514818329830126, 899, 4490095237049161754, 4553145451292752122, 4608327338168414662, 4608344715471844126, 4382009052687275730, 4157858343919652870, 4608261487973003534, 3526564795453294202, 3100011098748190726, 3460263901410074630, 4311354375931506694] ++ tail) = some tail from by
      intro tail
      rfl) suffix2128
  | decide +kernel

theorem ok_root_1_4_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_8.r T2_2.r T3_1.r T4_4.r T5_10.l suffix2128 = some suffix2129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_8.r T2_2.r T3_1.r T4_4.r T5_10.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2129
  | decide +kernel

theorem ok_root_1_4_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_8.r T2_2.r T3_1.r T4_4.r T5_10.r suffix2129 = some suffix2175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_8.r T2_2.r T3_1.r T4_4.r T5_10.r ([0, 1, 2569957129698017286, 1, 1, 1, 2542425925197594630, 0, 2164941061143552006, 3136584699902754822, 1, 1, 1, 335, 335, 1, 2273080177143447558, 1, 1, 1, 1, 2635981968917848070, 899, 2083893885823533062, 2393591907774844934, 3735842674783342598, 335, 1, 335, 2380665757456474118, 3397582886669680646, 1, 2237060150447759366, 1, 3775506473793744902, 1, 1, 1, 2425894718155227142, 1, 3627739009292374022, 1, 1, 2812826448768073734, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2175
  | decide +kernel

theorem ok_root_1_4_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_2.v).add T3_1.v).add T4_4.v).add T5_10.v) T1_8 T2_2 T3_1 T4_4 T5_10 suffix336 = some suffix2175 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_2 T3_1 T4_4 T5_10 suffix337 = some suffix2175
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix623)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix604)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix461)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix459)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix338)
            · exact ok_root_1_4_10_b0
            · exact ok_root_1_4_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix460)
            · exact ok_root_1_4_10_b2
            · exact ok_root_1_4_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix597)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix462)
            · exact ok_root_1_4_10_b4
            · exact ok_root_1_4_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix597)
            · exact ok_root_1_4_10_b6
            · exact ok_root_1_4_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix615)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix614)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix605)
            · exact ok_root_1_4_10_b8
            · exact ok_root_1_4_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix614)
            · exact ok_root_1_4_10_b10
            · exact ok_root_1_4_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix622)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix616)
            · exact ok_root_1_4_10_b12
            · exact ok_root_1_4_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix622)
            · exact ok_root_1_4_10_b14
            · exact ok_root_1_4_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1909)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1232)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1056)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix640)
            · exact ok_root_1_4_10_b16
            · exact ok_root_1_4_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1057)
            · exact ok_root_1_4_10_b18
            · exact ok_root_1_4_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1668)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1233)
            · exact ok_root_1_4_10_b20
            · exact ok_root_1_4_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1669)
            · exact ok_root_1_4_10_b22
            · exact ok_root_1_4_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2041)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1991)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1910)
            · exact ok_root_1_4_10_b24
            · exact ok_root_1_4_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1992)
            · exact ok_root_1_4_10_b26
            · exact ok_root_1_4_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2128)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2042)
            · exact ok_root_1_4_10_b28
            · exact ok_root_1_4_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2129)
            · exact ok_root_1_4_10_b30
            · exact ok_root_1_4_10_b31

theorem ok_root_1_4_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_8.l T2_2.l T3_1.l T4_4.l T5_11.l suffix2176 = some suffix2313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_8.l T2_2.l T3_1.l T4_4.l T5_11.l ([0, 1470912730255857650, 1237626995265770350, 5, 1534908774358192598, 1069881591926364642, 5, 782134992699398058, 5, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 0, 631, 631, 631, 631, 631, 631, 631, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 335, 631, 335, 631, 335, 631, 631, 631, 631, 631, 631, 631, 335, 631, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 5, 1088423825051227786, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 5, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 0, 631, 631, 631, 631, 631] ++ tail) = some tail from by
      intro tail
      rfl) suffix2313
  | decide +kernel

theorem ok_root_1_4_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_8.l T2_2.l T3_1.l T4_4.l T5_11.r suffix2313 = some suffix2316 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_8.l T2_2.l T3_1.l T4_4.l T5_11.r ([0, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2316
  | decide +kernel

theorem ok_root_1_4_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_8.l T2_2.l T3_1.l T4_4.r T5_11.l suffix2316 = some suffix2323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_8.l T2_2.l T3_1.l T4_4.r T5_11.l ([0, 449436003178910882, 954313446512857206, 1026643234102809198, 809803224037987094, 1517008295570452486, 1355564680088686598] ++ tail) = some tail from by
      intro tail
      rfl) suffix2323
  | decide +kernel

theorem ok_root_1_4_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_8.l T2_2.l T3_1.l T4_4.r T5_11.r suffix2323 = some suffix2324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_8.l T2_2.l T3_1.l T4_4.r T5_11.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2324
  | decide +kernel

theorem ok_root_1_4_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_8.l T2_2.l T3_1.r T4_4.l T5_11.l suffix2324 = some suffix2557 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_8.l T2_2.l T3_1.r T4_4.l T5_11.l ([0, 2380920304298890346, 5, 2471760941215539206, 2760702585711108470, 4608718565137806522, 3502533880084103454, 2633175321112744462, 2588599942601236486, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 335, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 335, 631, 335, 335, 335, 631, 335, 335, 335, 631, 335, 631, 335, 631, 335, 631, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 0, 631, 631, 631, 631, 631, 631, 0, 631, 631, 631, 631, 335, 631, 335, 631, 3601067713532121902, 631, 631, 631, 335, 631, 631, 631, 631, 4402356901624014050, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 0, 631, 631, 631, 631, 631, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 0, 631, 631, 631, 631, 0, 631, 4609083834465649198, 4609712363854881906] ++ tail) = some tail from by
      intro tail
      rfl) suffix2557
  | decide +kernel

theorem ok_root_1_4_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_8.l T2_2.l T3_1.r T4_4.l T5_11.r suffix2557 = some suffix2564 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_8.l T2_2.l T3_1.r T4_4.l T5_11.r ([0, 3128700141284892126, 2922066507541661450, 3465748618184034482, 3317464082225514162, 3346170141343708158, 3461728803815720338] ++ tail) = some tail from by
      intro tail
      rfl) suffix2564
  | decide +kernel

theorem ok_root_1_4_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_8.l T2_2.l T3_1.r T4_4.r T5_11.l suffix2564 = some suffix2573 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_8.l T2_2.l T3_1.r T4_4.r T5_11.l ([0, 2417541737634291718, 2679338810853982214, 3462098309230948358, 3335847917036389158, 2534450987614060550, 2724050111425314822, 3299872618239115270, 3511712602909593862] ++ tail) = some tail from by
      intro tail
      rfl) suffix2573
  | decide +kernel

theorem ok_root_1_4_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_8.l T2_2.l T3_1.r T4_4.r T5_11.r suffix2573 = some suffix2574 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_8.l T2_2.l T3_1.r T4_4.r T5_11.r ([2985882510699295962] ++ tail) = some tail from by
      intro tail
      rfl) suffix2574
  | decide +kernel

theorem ok_root_1_4_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_8.l T2_2.r T3_1.l T4_4.l T5_11.l suffix2574 = some suffix2577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_8.l T2_2.r T3_1.l T4_4.l T5_11.l ([0, 1884998223441958562, 1732856592610627846] ++ tail) = some tail from by
      intro tail
      rfl) suffix2577
  | decide +kernel

theorem ok_root_1_4_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_8.l T2_2.r T3_1.l T4_4.l T5_11.r suffix2577 = some suffix2577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_8.l T2_2.r T3_1.l T4_4.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2577
  | decide +kernel

theorem ok_root_1_4_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_8.l T2_2.r T3_1.l T4_4.r T5_11.l suffix2577 = some suffix2578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_8.l T2_2.r T3_1.l T4_4.r T5_11.l ([2489350485275537414] ++ tail) = some tail from by
      intro tail
      rfl) suffix2578
  | decide +kernel

theorem ok_root_1_4_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_8.l T2_2.r T3_1.l T4_4.r T5_11.r suffix2578 = some suffix2578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_8.l T2_2.r T3_1.l T4_4.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2578
  | decide +kernel

theorem ok_root_1_4_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_8.l T2_2.r T3_1.r T4_4.l T5_11.l suffix2578 = some suffix2584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_8.l T2_2.r T3_1.r T4_4.l T5_11.l ([0, 3379982305400615006, 4609955501529596342, 3075226084884873222, 3592263855342804998, 4015988217516011622] ++ tail) = some tail from by
      intro tail
      rfl) suffix2584
  | decide +kernel

theorem ok_root_1_4_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_8.l T2_2.r T3_1.r T4_4.l T5_11.r suffix2584 = some suffix2585 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_8.l T2_2.r T3_1.r T4_4.l T5_11.r ([4421827846440228194] ++ tail) = some tail from by
      intro tail
      rfl) suffix2585
  | decide +kernel

theorem ok_root_1_4_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_8.l T2_2.r T3_1.r T4_4.r T5_11.l suffix2585 = some suffix2590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_8.l T2_2.r T3_1.r T4_4.r T5_11.l ([0, 2606390117650120710, 2750843517287669766, 1, 3462199867650023430] ++ tail) = some tail from by
      intro tail
      rfl) suffix2590
  | decide +kernel

theorem ok_root_1_4_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_8.l T2_2.r T3_1.r T4_4.r T5_11.r suffix2590 = some suffix2591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_8.l T2_2.r T3_1.r T4_4.r T5_11.r ([3899691421222518790] ++ tail) = some tail from by
      intro tail
      rfl) suffix2591
  | decide +kernel

theorem ok_root_1_4_11_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.l.l T5_11.l.l suffix2592 = some suffix2593 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.l.l T5_11.l.l ([835404440654584698] ++ tail) = some tail from by
      intro tail
      rfl) suffix2593
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_02
