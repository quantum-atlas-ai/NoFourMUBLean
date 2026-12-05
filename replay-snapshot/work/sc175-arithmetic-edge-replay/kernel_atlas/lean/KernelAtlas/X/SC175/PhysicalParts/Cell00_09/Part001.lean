import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell00_09.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_8_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.l.v) T1_0.r T2_9.l T3_1.r T4_8.l T5_7.l suffix1323 = some suffix1328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.l.v) T1_0.r T2_9.l T3_1.r T4_8.l T5_7.l ([0, 2147093213215678470, 52734488927555966, 1317349444020715526, 7541304618222294] ++ tail) = some tail from by
      intro tail
      rfl) suffix1328
  | decide +kernel

theorem ok_root_1_8_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_0.r T2_9.l T3_1.r T4_8.l T5_7.r suffix1328 = some suffix1329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_0.r T2_9.l T3_1.r T4_8.l T5_7.r ([8533897618888106] ++ tail) = some tail from by
      intro tail
      rfl) suffix1329
  | decide +kernel

theorem ok_root_1_8_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_7.l.v) T1_0.r T2_9.l T3_1.r T4_8.r T5_7.l suffix1329 = some suffix1330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_7.l.v) T1_0.r T2_9.l T3_1.r T4_8.r T5_7.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1330
  | decide +kernel

theorem ok_root_1_8_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_7.r.v) T1_0.r T2_9.l T3_1.r T4_8.r T5_7.r suffix1330 = some suffix1331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_7.r.v) T1_0.r T2_9.l T3_1.r T4_8.r T5_7.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1331
  | decide +kernel

theorem ok_root_1_8_7_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.l T3_1.l.l T4_8.l.l T5_7.l.l suffix1332 = some suffix1333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.l T3_1.l.l T4_8.l.l T5_7.l.l ([4610287610336941914] ++ tail) = some tail from by
      intro tail
      rfl) suffix1333
  | decide +kernel

theorem ok_root_1_8_7_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.l T3_1.l.l T4_8.l.l T5_7.l.r suffix1333 = some suffix1334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.l T3_1.l.l T4_8.l.l T5_7.l.r ([4267802769303894090] ++ tail) = some tail from by
      intro tail
      rfl) suffix1334
  | decide +kernel

theorem ok_root_1_8_7_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.l T3_1.l.l T4_8.l.r T5_7.l.l suffix1334 = some suffix1335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.l T3_1.l.l T4_8.l.r T5_7.l.l ([4511556001144510706] ++ tail) = some tail from by
      intro tail
      rfl) suffix1335
  | decide +kernel

theorem ok_root_1_8_7_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.l T3_1.l.l T4_8.l.r T5_7.l.r suffix1335 = some suffix1336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.l T3_1.l.l T4_8.l.r T5_7.l.r ([4277214588430440906] ++ tail) = some tail from by
      intro tail
      rfl) suffix1336
  | decide +kernel

theorem ok_root_1_8_7_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.l T3_1.l.r T4_8.l.l T5_7.l.l suffix1336 = some suffix1369 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.l T3_1.l.r T4_8.l.l T5_7.l.l ([0, 947, 947, 947, 567, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 567, 567, 947, 947, 947, 567, 947, 947, 947, 567, 947, 947, 947, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix1369
  | decide +kernel

theorem ok_root_1_8_7_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.l T3_1.l.r T4_8.l.l T5_7.l.r suffix1369 = some suffix1398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.l T3_1.l.r T4_8.l.l T5_7.l.r ([0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 9, 567, 4609759836304267274, 947, 9, 567, 693075848895907370, 947, 9, 567, 947, 947, 947, 567, 947] ++ tail) = some tail from by
      intro tail
      rfl) suffix1398
  | decide +kernel

theorem ok_root_1_8_7_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.l T3_1.l.r T4_8.l.r T5_7.l.l suffix1398 = some suffix1425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.l T3_1.l.r T4_8.l.r T5_7.l.l ([0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix1425
  | decide +kernel

theorem ok_root_1_8_7_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.l T3_1.l.r T4_8.l.r T5_7.l.r suffix1425 = some suffix1447 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.l T3_1.l.r T4_8.l.r T5_7.l.r ([0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix1447
  | decide +kernel

theorem ok_root_1_8_7_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.r T3_1.l.l T4_8.l.l T5_7.l.l suffix1447 = some suffix1448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.r T3_1.l.l T4_8.l.l T5_7.l.l ([4610173149408368546] ++ tail) = some tail from by
      intro tail
      rfl) suffix1448
  | decide +kernel

theorem ok_root_1_8_7_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.r T3_1.l.l T4_8.l.l T5_7.l.r suffix1448 = some suffix1449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.r T3_1.l.l T4_8.l.l T5_7.l.r ([4195595641596737682] ++ tail) = some tail from by
      intro tail
      rfl) suffix1449
  | decide +kernel

theorem ok_root_1_8_7_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.r T3_1.l.l T4_8.l.r T5_7.l.l suffix1449 = some suffix1450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.r T3_1.l.l T4_8.l.r T5_7.l.l ([4610617385928481106] ++ tail) = some tail from by
      intro tail
      rfl) suffix1450
  | decide +kernel

theorem ok_root_1_8_7_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.r T3_1.l.l T4_8.l.r T5_7.l.r suffix1450 = some suffix1451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.r T3_1.l.l T4_8.l.r T5_7.l.r ([4196000261447604730] ++ tail) = some tail from by
      intro tail
      rfl) suffix1451
  | decide +kernel

theorem ok_root_1_8_7_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.r T3_1.l.r T4_8.l.l T5_7.l.l suffix1451 = some suffix1484 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.r T3_1.l.r T4_8.l.l T5_7.l.l ([0, 947, 715, 947, 715, 947, 947, 947, 947, 715, 715, 715, 715, 715, 715, 715, 715, 947, 715, 947, 715, 947, 947, 947, 947, 715, 715, 715, 715, 715, 715, 715, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix1484
  | decide +kernel

theorem ok_root_1_8_7_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.r T3_1.l.r T4_8.l.l T5_7.l.r suffix1484 = some suffix1517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.r T3_1.l.r T4_8.l.l T5_7.l.r ([0, 715, 947, 715, 947, 947, 947, 947, 947, 715, 715, 715, 715, 715, 715, 715, 715, 715, 947, 715, 715, 947, 947, 715, 947, 715, 715, 715, 715, 715, 715, 715, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix1517
  | decide +kernel

theorem ok_root_1_8_7_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.r T3_1.l.r T4_8.l.r T5_7.l.l suffix1517 = some suffix1550 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.r T3_1.l.r T4_8.l.r T5_7.l.l ([0, 947, 567, 567, 567, 947, 567, 567, 567, 715, 715, 947, 715, 947, 715, 947, 567, 567, 567, 567, 567, 567, 567, 567, 567, 715, 715, 947, 567, 715, 567, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix1550
  | decide +kernel

theorem ok_root_1_8_7_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.r T3_1.l.r T4_8.l.r T5_7.l.r suffix1550 = some suffix1583 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.r T3_1.l.r T4_8.l.r T5_7.l.r ([0, 567, 947, 567, 567, 567, 567, 567, 567, 715, 715, 567, 715, 715, 715, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 715, 567, 567, 567, 567, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix1583
  | decide +kernel

theorem ok_root_1_8_7_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.l T3_1.l.l T4_8.l.l T5_7.l.l suffix1583 = some suffix1584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.l T3_1.l.l T4_8.l.l T5_7.l.l ([4609962558936585714] ++ tail) = some tail from by
      intro tail
      rfl) suffix1584
  | decide +kernel

theorem ok_root_1_8_7_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.l T3_1.l.l T4_8.l.l T5_7.l.r suffix1584 = some suffix1585 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.l T3_1.l.l T4_8.l.l T5_7.l.r ([4609821349278709490] ++ tail) = some tail from by
      intro tail
      rfl) suffix1585
  | decide +kernel

theorem ok_root_1_8_7_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.l T3_1.l.l T4_8.l.r T5_7.l.l suffix1585 = some suffix1586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.l T3_1.l.l T4_8.l.r T5_7.l.l ([4466164175780976522] ++ tail) = some tail from by
      intro tail
      rfl) suffix1586
  | decide +kernel

theorem ok_root_1_8_7_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.l T3_1.l.l T4_8.l.r T5_7.l.r suffix1586 = some suffix1587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.l T3_1.l.l T4_8.l.r T5_7.l.r ([4484090132604917890] ++ tail) = some tail from by
      intro tail
      rfl) suffix1587
  | decide +kernel

theorem ok_root_1_8_7_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.l T3_1.l.r T4_8.l.l T5_7.l.l suffix1587 = some suffix1614 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.l T3_1.l.r T4_8.l.l T5_7.l.l ([0, 4609338354361332922, 9, 947, 567, 947, 4500856345856057894, 947, 567, 947, 947, 947, 567, 947, 947, 947, 567, 4609259215360947466, 4410723059830313446, 4609021867063014334, 9, 4609276884772533482, 4609223979424126274, 4356477708781453598, 4248338446677205454, 4608925406652649918, 4518756536890085958] ++ tail) = some tail from by
      intro tail
      rfl) suffix1614
  | decide +kernel

theorem ok_root_1_8_7_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.l T3_1.l.r T4_8.l.l T5_7.l.r suffix1614 = some suffix1637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.l T3_1.l.r T4_8.l.l T5_7.l.r ([0, 9, 567, 9, 9, 567, 9, 9, 9, 567, 4609425774024931082, 947, 9, 567, 567, 9, 9, 9, 9, 9, 9, 567, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1637
  | decide +kernel

theorem ok_root_1_8_7_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.l T3_1.l.r T4_8.l.r T5_7.l.l suffix1637 = some suffix1667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.l T3_1.l.r T4_8.l.r T5_7.l.l ([0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix1667
  | decide +kernel

theorem ok_root_1_8_7_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.l T3_1.l.r T4_8.l.r T5_7.l.r suffix1667 = some suffix1700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.l T3_1.l.r T4_8.l.r T5_7.l.r ([0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix1700
  | decide +kernel

theorem ok_root_1_8_7_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.r T3_1.l.l T4_8.l.l T5_7.l.l suffix1700 = some suffix1701 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.r T3_1.l.l T4_8.l.l T5_7.l.l ([4609786542561908282] ++ tail) = some tail from by
      intro tail
      rfl) suffix1701
  | decide +kernel

theorem ok_root_1_8_7_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.r T3_1.l.l T4_8.l.l T5_7.l.r suffix1701 = some suffix1702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.r T3_1.l.l T4_8.l.l T5_7.l.r ([4609618944616585042] ++ tail) = some tail from by
      intro tail
      rfl) suffix1702
  | decide +kernel

theorem ok_root_1_8_7_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.r T3_1.l.l T4_8.l.r T5_7.l.l suffix1702 = some suffix1703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.r T3_1.l.l T4_8.l.r T5_7.l.l ([4610199984271341522] ++ tail) = some tail from by
      intro tail
      rfl) suffix1703
  | decide +kernel

theorem ok_root_1_8_7_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.r T3_1.l.l T4_8.l.r T5_7.l.r suffix1703 = some suffix1704 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.r T3_1.l.l T4_8.l.r T5_7.l.r ([4610058757429385442] ++ tail) = some tail from by
      intro tail
      rfl) suffix1704
  | decide +kernel

theorem ok_root_1_8_7_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.r T3_1.l.r T4_8.l.l T5_7.l.l suffix1704 = some suffix1737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.r T3_1.l.r T4_8.l.l T5_7.l.l ([0, 947, 947, 947, 947, 947, 947, 947, 947, 715, 715, 715, 715, 947, 715, 715, 715, 4608969047563654118, 4608916142198461506, 4609232852767872266, 4609179947419465058, 4383428877671989606, 4284296806232547854, 947, 947, 4608889848383558646, 715, 4609162441090872602, 715, 4374333674537427358, 4284217607035667014, 947, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix1737
  | decide +kernel

theorem ok_root_1_8_7_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.r T3_1.l.r T4_8.l.l T5_7.l.r suffix1737 = some suffix1769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.r T3_1.l.r T4_8.l.l T5_7.l.r ([0, 947, 9, 715, 4609390546694829866, 947, 4329472908634326026, 567, 947, 715, 715, 715, 715, 715, 715, 715, 715, 9, 4609127042079446458, 9, 9, 9, 947, 4248329208202437614, 715, 715, 715, 715, 715, 715, 715, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix1769
  | decide +kernel

theorem ok_root_1_8_7_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.r T3_1.l.r T4_8.l.r T5_7.l.l suffix1769 = some suffix1802 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.r T3_1.l.r T4_8.l.r T5_7.l.l ([0, 567, 567, 567, 567, 567, 567, 567, 567, 715, 567, 567, 567, 947, 567, 567, 567, 4609531842293831258, 567, 567, 567, 567, 567, 567, 567, 4609479014212941410, 715, 4609839559155644370, 567, 947, 567, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix1802
  | decide +kernel

theorem ok_root_1_8_7_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.r T3_1.l.r T4_8.l.r T5_7.l.r suffix1802 = some suffix1835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.r T3_1.l.r T4_8.l.r T5_7.l.r ([0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix1835
  | decide +kernel

theorem ok_root_1_8_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.l.v).add T4_8.l.v).add T5_7.l.v) T1_0.r T2_9.r T3_1.l T4_8.l T5_7.l suffix1331 = some suffix1835 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_9.r T3_1.l T4_8.l T5_7.l suffix1332 = some suffix1835
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1583)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1447)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1336)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1334)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1333)
            · exact ok_root_1_8_7_b24_b0
            · exact ok_root_1_8_7_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1335)
            · exact ok_root_1_8_7_b24_b2
            · exact ok_root_1_8_7_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1398)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1369)
            · exact ok_root_1_8_7_b24_b4
            · exact ok_root_1_8_7_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1425)
            · exact ok_root_1_8_7_b24_b6
            · exact ok_root_1_8_7_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1451)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1449)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1448)
            · exact ok_root_1_8_7_b24_b8
            · exact ok_root_1_8_7_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1450)
            · exact ok_root_1_8_7_b24_b10
            · exact ok_root_1_8_7_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1517)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1484)
            · exact ok_root_1_8_7_b24_b12
            · exact ok_root_1_8_7_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1550)
            · exact ok_root_1_8_7_b24_b14
            · exact ok_root_1_8_7_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1700)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1587)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1585)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1584)
            · exact ok_root_1_8_7_b24_b16
            · exact ok_root_1_8_7_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1586)
            · exact ok_root_1_8_7_b24_b18
            · exact ok_root_1_8_7_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1637)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1614)
            · exact ok_root_1_8_7_b24_b20
            · exact ok_root_1_8_7_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1667)
            · exact ok_root_1_8_7_b24_b22
            · exact ok_root_1_8_7_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1704)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1702)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1701)
            · exact ok_root_1_8_7_b24_b24
            · exact ok_root_1_8_7_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1703)
            · exact ok_root_1_8_7_b24_b26
            · exact ok_root_1_8_7_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1769)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1737)
            · exact ok_root_1_8_7_b24_b28
            · exact ok_root_1_8_7_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1802)
            · exact ok_root_1_8_7_b24_b30
            · exact ok_root_1_8_7_b24_b31

theorem ok_root_1_8_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.l.v).add T4_8.l.v).add T5_7.r.v) T1_0.r T2_9.r T3_1.l T4_8.l T5_7.r suffix1835 = some suffix1931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.l.v).add T4_8.l.v).add T5_7.r.v) T1_0.r T2_9.r T3_1.l T4_8.l T5_7.r ([0, 3853260497387198714, 3808567548409731650, 782294186628823322, 8844664519105682, 13, 3799428407659182690, 1150907207720966798, 13, 0, 13, 947, 715, 715, 947, 4420837195330886114, 567, 567, 3619073316491369106, 567, 715, 13, 567, 715, 3727062950499879554, 567, 3372026246879640918, 2263437052162624542, 4177264584346490890, 4159619621433186658, 0, 9, 9, 9, 9, 9, 737294087691049302, 2064979619753749130, 4141033477087574106, 4114390110995806626, 3708837446181370418, 0, 9, 4609328828107102058, 9, 1200487232320829390, 9, 715, 715, 9, 715, 715, 4167307648050660962, 9, 9, 9, 715, 9, 9, 715, 9, 2955856845985392770, 0, 567, 4483491766410475770, 567, 567, 567, 660239793126152858, 567, 567, 715, 4456426188156066058, 567, 4321714023038458474, 567, 715, 567, 567, 567, 9, 567, 567, 567, 9, 567, 567, 715, 4609161668088960994, 567, 567, 567, 1172907147074144738, 567, 567, 2569074897248127722] ++ tail) = some tail from by
      intro tail
      rfl) suffix1931
  | decide +kernel

theorem ok_root_1_8_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_7.l.v) T1_0.r T2_9.r T3_1.l T4_8.r T5_7.l suffix1931 = some suffix2115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_7.l.v) T1_0.r T2_9.r T3_1.l T4_8.r T5_7.l ([0, 4169476303734446642, 4142480630568983354, 1522214172229433514, 3202055252190854414, 4331711185587018434, 4232543629337549738, 0, 567, 567, 567, 567, 947, 567, 4098183624686313110, 947, 947, 567, 947, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 4196919863857388854, 567, 567, 567, 567, 567, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 3485782800731471078, 2967868585953189486, 5, 4115032843627796922, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 3147608291199163322, 4295247351825570114, 4295176562392701498, 5, 4007188421884779274, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 0, 5, 567, 567, 567, 567, 5, 567, 567, 567, 567, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix2115
  | decide +kernel

theorem ok_root_1_8_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_7.r.v) T1_0.r T2_9.r T3_1.l T4_8.r T5_7.r suffix2115 = some suffix2149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_7.r.v) T1_0.r T2_9.r T3_1.l T4_8.r T5_7.r ([0, 2570952860964429494, 4051946775131462346, 8801633211538614, 4123881094934346522, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 2065524959229431318, 2760605680103595998] ++ tail) = some tail from by
      intro tail
      rfl) suffix2149
  | decide +kernel

theorem ok_root_1_8_7_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.l T3_1.r.l T4_8.l.l T5_7.l.l suffix2150 = some suffix2175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.l T3_1.r.l T4_8.l.l T5_7.l.l ([0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947] ++ tail) = some tail from by
      intro tail
      rfl) suffix2175
  | decide +kernel

theorem ok_root_1_8_7_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.l T3_1.r.l T4_8.l.l T5_7.l.r suffix2175 = some suffix2196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.l T3_1.r.l T4_8.l.l T5_7.l.r ([0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 220602662920189058, 947, 947, 947, 947, 947, 239481586666434566, 947, 947] ++ tail) = some tail from by
      intro tail
      rfl) suffix2196
  | decide +kernel

theorem ok_root_1_8_7_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.l T3_1.r.l T4_8.l.r T5_7.l.l suffix2196 = some suffix2211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.l T3_1.r.l T4_8.l.r T5_7.l.l ([0, 947, 567, 947, 947, 567, 567, 567, 567, 567, 567, 947, 567, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix2211
  | decide +kernel

theorem ok_root_1_8_7_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.l T3_1.r.l T4_8.l.r T5_7.l.r suffix2211 = some suffix2227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.l T3_1.r.l T4_8.l.r T5_7.l.r ([0, 567, 567, 567, 947, 947, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix2227
  | decide +kernel

theorem ok_root_1_8_7_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.l T3_1.r.r T4_8.l.l T5_7.l.l suffix2227 = some suffix2228 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.l T3_1.r.r T4_8.l.l T5_7.l.l ([7137340601995566] ++ tail) = some tail from by
      intro tail
      rfl) suffix2228
  | decide +kernel

theorem ok_root_1_8_7_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.l T3_1.r.r T4_8.l.l T5_7.l.r suffix2228 = some suffix2229 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.l T3_1.r.r T4_8.l.l T5_7.l.r ([153119577493930358] ++ tail) = some tail from by
      intro tail
      rfl) suffix2229
  | decide +kernel

theorem ok_root_1_8_7_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.l T3_1.r.r T4_8.l.r T5_7.l.l suffix2229 = some suffix2230 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.l T3_1.r.r T4_8.l.r T5_7.l.l ([7409820985611810] ++ tail) = some tail from by
      intro tail
      rfl) suffix2230
  | decide +kernel

theorem ok_root_1_8_7_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.l T3_1.r.r T4_8.l.r T5_7.l.r suffix2230 = some suffix2231 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.l T3_1.r.r T4_8.l.r T5_7.l.r ([504400755560768762] ++ tail) = some tail from by
      intro tail
      rfl) suffix2231
  | decide +kernel

theorem ok_root_1_8_7_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.r T3_1.r.l T4_8.l.l T5_7.l.l suffix2231 = some suffix2264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.r T3_1.r.l T4_8.l.l T5_7.l.l ([0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 715, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 715, 947, 715, 947, 947, 947, 947] ++ tail) = some tail from by
      intro tail
      rfl) suffix2264
  | decide +kernel

theorem ok_root_1_8_7_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.r T3_1.r.l T4_8.l.l T5_7.l.r suffix2264 = some suffix2297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.r T3_1.r.l T4_8.l.l T5_7.l.r ([0, 947, 947, 947, 947, 947, 947, 947, 947, 715, 947, 715, 715, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 715, 715, 715, 715, 947, 947, 947, 947] ++ tail) = some tail from by
      intro tail
      rfl) suffix2297
  | decide +kernel

theorem ok_root_1_8_7_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.r T3_1.r.l T4_8.l.r T5_7.l.l suffix2297 = some suffix2330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.r T3_1.r.l T4_8.l.r T5_7.l.l ([0, 947, 947, 947, 567, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 567, 567, 567, 947, 947, 947, 567, 947, 715, 947, 567, 947, 947, 947, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix2330
  | decide +kernel

theorem ok_root_1_8_7_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.r T3_1.r.l T4_8.l.r T5_7.l.r suffix2330 = some suffix2363 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.r T3_1.r.l T4_8.l.r T5_7.l.r ([0, 567, 947, 567, 567, 947, 947, 567, 567, 715, 715, 567, 567, 947, 947, 947, 947, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 947, 947, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix2363
  | decide +kernel

theorem ok_root_1_8_7_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.r T3_1.r.r T4_8.l.l T5_7.l.l suffix2363 = some suffix2384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.r T3_1.r.r T4_8.l.l T5_7.l.l ([0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947] ++ tail) = some tail from by
      intro tail
      rfl) suffix2384
  | decide +kernel

theorem ok_root_1_8_7_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.r T3_1.r.r T4_8.l.l T5_7.l.r suffix2384 = some suffix2405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.r T3_1.r.r T4_8.l.l T5_7.l.r ([0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 5774066711303110, 947, 947, 947, 947, 947, 947, 947, 947, 947] ++ tail) = some tail from by
      intro tail
      rfl) suffix2405
  | decide +kernel

theorem ok_root_1_8_7_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.r T3_1.r.r T4_8.l.r T5_7.l.l suffix2405 = some suffix2429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.r T3_1.r.r T4_8.l.r T5_7.l.l ([0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947] ++ tail) = some tail from by
      intro tail
      rfl) suffix2429
  | decide +kernel

theorem ok_root_1_8_7_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.r T3_1.r.r T4_8.l.r T5_7.l.r suffix2429 = some suffix2455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.r T3_1.r.r T4_8.l.r T5_7.l.r ([0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 567, 567, 947, 947, 947, 947, 947, 947, 567, 947, 947, 947, 947] ++ tail) = some tail from by
      intro tail
      rfl) suffix2455
  | decide +kernel

theorem ok_root_1_8_7_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.l T3_1.r.l T4_8.l.l T5_7.l.l suffix2455 = some suffix2469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.l T3_1.r.l T4_8.l.l T5_7.l.l ([0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 3279783919324602374, 3334135063789862918, 3198851127531560966, 1694579474805305350] ++ tail) = some tail from by
      intro tail
      rfl) suffix2469
  | decide +kernel

theorem ok_root_1_8_7_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.l T3_1.r.l T4_8.l.l T5_7.l.r suffix2469 = some suffix2486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.l T3_1.r.l T4_8.l.l T5_7.l.r ([0, 2667637374756003950, 2127038353834000742, 947, 9, 567, 947, 1604318190458007558, 1086131747868389382, 947, 5541039632732494, 9, 9, 2973512799409586294, 2658150874331062590, 1280041781407559686, 734851371860914182] ++ tail) = some tail from by
      intro tail
      rfl) suffix2486
  | decide +kernel

theorem ok_root_1_8_7_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.l T3_1.r.l T4_8.l.r T5_7.l.l suffix2486 = some suffix2507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.l T3_1.r.l T4_8.l.r T5_7.l.l ([0, 567, 567, 567, 567, 567, 567, 567, 947, 567, 567, 567, 567, 567, 567, 567, 567, 1451772380332437510, 567, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix2507
  | decide +kernel

theorem ok_root_1_8_7_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.l T3_1.r.l T4_8.l.r T5_7.l.r suffix2507 = some suffix2531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.l T3_1.r.l T4_8.l.r T5_7.l.r ([0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix2531
  | decide +kernel

theorem ok_root_1_8_7_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.l T3_1.r.r T4_8.l.l T5_7.l.l suffix2531 = some suffix2532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.l T3_1.r.r T4_8.l.l T5_7.l.l ([961451723806945286] ++ tail) = some tail from by
      intro tail
      rfl) suffix2532
  | decide +kernel

theorem ok_root_1_8_7_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.l T3_1.r.r T4_8.l.l T5_7.l.r suffix2532 = some suffix2533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.l T3_1.r.r T4_8.l.l T5_7.l.r ([6380834080281150] ++ tail) = some tail from by
      intro tail
      rfl) suffix2533
  | decide +kernel

theorem ok_root_1_8_7_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.l T3_1.r.r T4_8.l.r T5_7.l.l suffix2533 = some suffix2534 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.l T3_1.r.r T4_8.l.r T5_7.l.l ([7128801896411726] ++ tail) = some tail from by
      intro tail
      rfl) suffix2534
  | decide +kernel

theorem ok_root_1_8_7_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.l T3_1.r.r T4_8.l.r T5_7.l.r suffix2534 = some suffix2535 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.l T3_1.r.r T4_8.l.r T5_7.l.r ([63048641394328010] ++ tail) = some tail from by
      intro tail
      rfl) suffix2535
  | decide +kernel

theorem ok_root_1_8_7_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.r T3_1.r.l T4_8.l.l T5_7.l.l suffix2535 = some suffix2566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.r T3_1.r.l T4_8.l.l T5_7.l.l ([0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 715, 947, 947, 947, 947, 1, 3387751485891780630, 947, 947, 1, 947, 947, 3482362279517822982, 947, 947, 947, 2252669282149089286, 947, 947] ++ tail) = some tail from by
      intro tail
      rfl) suffix2566
  | decide +kernel

theorem ok_root_1_8_7_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.r T3_1.r.l T4_8.l.l T5_7.l.r suffix2566 = some suffix2599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.r T3_1.r.l T4_8.l.l T5_7.l.r ([0, 947, 947, 947, 947, 947, 1225549762241515526, 947, 947, 715, 715, 715, 715, 947, 947, 947, 947, 3225542682929717446, 9, 947, 2847222739224535470, 1973393414668972038, 1657895279148683270, 947, 869765803778158598, 3279489069895336214, 3108273076268474822, 715, 715, 2027269484497154054, 1738766541298921478, 947, 947] ++ tail) = some tail from by
      intro tail
      rfl) suffix2599
  | decide +kernel

theorem ok_root_1_8_7_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.r T3_1.r.l T4_8.l.r T5_7.l.l suffix2599 = some suffix2632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.r T3_1.r.l T4_8.l.r T5_7.l.l ([0, 567, 567, 567, 567, 947, 567, 567, 567, 947, 567, 567, 567, 947, 947, 947, 567, 947, 567, 567, 567, 947, 567, 567, 567, 947, 567, 567, 567, 947, 947, 947, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix2632
  | decide +kernel

theorem ok_root_1_8_7_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.r T3_1.r.l T4_8.l.r T5_7.l.r suffix2632 = some suffix2665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.r T3_1.r.l T4_8.l.r T5_7.l.r ([0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix2665
  | decide +kernel

theorem ok_root_1_8_7_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.r T3_1.r.r T4_8.l.l T5_7.l.l suffix2665 = some suffix2666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.r T3_1.r.r T4_8.l.l T5_7.l.l ([916134381363826694] ++ tail) = some tail from by
      intro tail
      rfl) suffix2666
  | decide +kernel

theorem ok_root_1_8_7_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.r T3_1.r.r T4_8.l.l T5_7.l.r suffix2666 = some suffix2667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.r T3_1.r.r T4_8.l.l T5_7.l.r ([6037880916718206] ++ tail) = some tail from by
      intro tail
      rfl) suffix2667
  | decide +kernel

theorem ok_root_1_8_7_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.r T3_1.r.r T4_8.l.r T5_7.l.l suffix2667 = some suffix2693 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.r T3_1.r.r T4_8.l.r T5_7.l.l ([0, 947, 947, 947, 567, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 1, 947, 6469275073827734, 567, 947, 947, 947, 567, 6082195676206070, 6442723426571530, 947] ++ tail) = some tail from by
      intro tail
      rfl) suffix2693
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_09
