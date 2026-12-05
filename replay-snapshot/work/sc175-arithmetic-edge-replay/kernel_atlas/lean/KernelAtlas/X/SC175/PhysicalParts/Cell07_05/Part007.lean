import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell07_05.Part006

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_11_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.l.v).add T5_9.l.v) T1_7.l T2_5.l T3_10.l T4_11.l T5_9.l suffix7748 = some suffix7822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.l.v).add T5_9.l.v) T1_7.l T2_5.l T3_10.l T4_11.l T5_9.l ([0, 9, 9, 3623034948335875790, 9, 9, 0, 83, 83, 159, 159, 159, 159, 83, 159, 83, 9, 159, 83, 159, 9, 0, 159, 159, 159, 159, 159, 159, 9, 0, 83, 159, 83, 83, 83, 83, 83, 83, 83, 159, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 159, 83, 83, 3626935001979889922, 9, 9, 9, 0, 83, 83, 83, 9, 159, 83, 83, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7822
  | decide +kernel

theorem ok_root_10_11_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.l.v).add T5_9.r.v) T1_7.l T2_5.l T3_10.l T4_11.l T5_9.r suffix7822 = some suffix7823 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.l.v).add T5_9.r.v) T1_7.l T2_5.l T3_10.l T4_11.l T5_9.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7823
  | decide +kernel

theorem ok_root_10_11_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.r.v).add T5_9.l.v) T1_7.l T2_5.l T3_10.l T4_11.r T5_9.l suffix7823 = some suffix7946 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.r.v).add T5_9.l.v) T1_7.l T2_5.l T3_10.l T4_11.r T5_9.l ([0, 1015442965024879650, 3443190932347380078, 3501552184915952922, 3707359083102461958, 0, 83, 6346069113550330, 83, 83, 83, 83, 6768075034171194, 83, 6838537936312250, 83, 83, 915616105274127994, 1369534089379025606, 0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 0, 83, 83, 83, 83, 83, 159, 83, 83, 83, 0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 4607230381444736250, 2813327875239757938, 0, 9, 7313268917385434, 9, 83, 9, 7234138490329226, 9, 1122588174786663818, 0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 9, 9, 83, 9, 83, 83, 83, 83, 3689788498281384330, 0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 4607471750217418778] ++ tail) = some tail from by
      intro tail
      rfl) suffix7946
  | decide +kernel

theorem ok_root_10_11_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.r.v).add T5_9.r.v) T1_7.l T2_5.l T3_10.l T4_11.r T5_9.r suffix7946 = some suffix7947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.r.v).add T5_9.r.v) T1_7.l T2_5.l T3_10.l T4_11.r T5_9.r ([4319794981526374962] ++ tail) = some tail from by
      intro tail
      rfl) suffix7947
  | decide +kernel

theorem ok_root_10_11_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.l.v).add T5_9.l.v) T1_7.l T2_5.l T3_10.r T4_11.l T5_9.l suffix7947 = some suffix7996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.l.v).add T5_9.l.v) T1_7.l T2_5.l T3_10.r T4_11.l T5_9.l ([0, 9, 4421810951705008370, 9, 4610543661447903578, 3719239986677214390, 9, 0, 83, 83, 83, 83, 83, 159, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 9, 83, 83, 83, 83, 83, 83, 83, 159, 83, 83, 4496670079897385026, 4610855093406244070, 4610288115599776386, 4610191246672755490, 9, 9, 3746200338207481054, 9, 4610802729156197646, 4610688285197893014] ++ tail) = some tail from by
      intro tail
      rfl) suffix7996
  | decide +kernel

theorem ok_root_10_11_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.l.v).add T5_9.r.v) T1_7.l T2_5.l T3_10.r T4_11.l T5_9.r suffix7996 = some suffix7997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.l.v).add T5_9.r.v) T1_7.l T2_5.l T3_10.r T4_11.l T5_9.r ([4145740877805472062] ++ tail) = some tail from by
      intro tail
      rfl) suffix7997
  | decide +kernel

theorem ok_root_10_11_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.r.v).add T5_9.l.v) T1_7.l T2_5.l T3_10.r T4_11.r T5_9.l suffix7997 = some suffix8128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.r.v).add T5_9.l.v) T1_7.l T2_5.l T3_10.r T4_11.r T5_9.l ([0, 4609832166066410858, 4609691239255828178, 4608847262545605430, 21, 0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 0, 83, 83, 83, 83, 159, 83, 83, 83, 83, 83, 83, 83, 83, 159, 83, 83, 83, 159, 83, 83, 0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 4608236521023984958, 4609672784997005378, 21, 4609101396045272674, 21, 4610562120399337898, 9, 0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 4527994028005370094, 0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 4608492070998701834, 4610112580411849386, 4609998119290428242, 4609497159597988026, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix8128
  | decide +kernel

theorem ok_root_10_11_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.r.v).add T5_9.r.v) T1_7.l T2_5.l T3_10.r T4_11.r T5_9.r suffix8128 = some suffix8135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.r.v).add T5_9.r.v) T1_7.l T2_5.l T3_10.r T4_11.r T5_9.r ([0, 4609250799151024498, 21, 21, 9, 4608846488436431346, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix8135
  | decide +kernel

theorem ok_root_10_11_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_10.l.v).add T4_11.l.v).add T5_9.l.v) T1_7.l T2_5.r T3_10.l T4_11.l T5_9.l suffix8135 = some suffix8375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_10.l.v).add T4_11.l.v).add T5_9.l.v) T1_7.l T2_5.r T3_10.l T4_11.l T5_9.l ([0, 692053397581380402, 0, 159, 159, 159, 159, 83, 159, 159, 159, 159, 159, 159, 159, 159, 7058191203874938, 159, 159, 159, 159, 159, 6987813936855194, 159, 159, 159, 159, 664231763374488290, 0, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 2570193727983308070, 0, 83, 159, 83, 83, 83, 159, 83, 83, 159, 159, 83, 159, 159, 159, 83, 83, 159, 159, 83, 83, 83, 159, 83, 83, 159, 159, 83, 159, 159, 159, 83, 83, 0, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 133395877425626382, 0, 159, 159, 159, 159, 159, 159, 159, 159, 6917436669827266, 159, 159, 159, 159, 159, 159, 5923356985458134, 0, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 2696100234804678654, 0, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 0, 159, 159, 159, 159, 159, 159, 159, 159, 9, 628967968749976298, 9, 2120111228723432614, 0, 159, 83, 159, 159, 159, 83, 83, 159, 159, 159, 159, 159, 159, 83, 159, 911, 9, 911, 9, 9, 911, 9, 9, 159, 911, 159, 2480025304830086390, 133378512872815734, 2048062070001249870, 0, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 9, 911, 9, 1967445877452434950, 159, 911, 159, 1, 911, 1097926338173898046, 1, 911, 159, 2542908032679907206] ++ tail) = some tail from by
      intro tail
      rfl) suffix8375
  | decide +kernel

theorem ok_root_10_11_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_10.l.v).add T4_11.l.v).add T5_9.r.v) T1_7.l T2_5.r T3_10.l T4_11.l T5_9.r suffix8375 = some suffix8376 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_10.l.v).add T4_11.l.v).add T5_9.r.v) T1_7.l T2_5.r T3_10.l T4_11.l T5_9.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix8376
  | decide +kernel

theorem ok_root_10_11_9_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.r.l T5_9.l.l suffix8377 = some suffix8402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.r.l T5_9.l.l ([0, 6249320755713570, 17, 83, 159, 83, 83, 6143759116605010, 17, 159, 159, 83, 159, 6688910264055642, 6205340307445234, 83, 159, 83, 5888921485358490, 6600940810983298, 6099787266651682, 159, 159, 911, 5704169306355178] ++ tail) = some tail from by
      intro tail
      rfl) suffix8402
  | decide +kernel

theorem ok_root_10_11_9_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.r.l T5_9.l.r suffix8402 = some suffix8403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.r.l T5_9.l.r ([608548810527864906] ++ tail) = some tail from by
      intro tail
      rfl) suffix8403
  | decide +kernel

theorem ok_root_10_11_9_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.r.r T5_9.l.l suffix8403 = some suffix8404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.r.r T5_9.l.l ([1233994843227206826] ++ tail) = some tail from by
      intro tail
      rfl) suffix8404
  | decide +kernel

theorem ok_root_10_11_9_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.r.r T5_9.l.r suffix8404 = some suffix8405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.r.r T5_9.l.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix8405
  | decide +kernel

theorem ok_root_10_11_9_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.r.l T5_9.l.l suffix8405 = some suffix8438 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.r.l T5_9.l.l ([0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix8438
  | decide +kernel

theorem ok_root_10_11_9_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.r.l T5_9.l.r suffix8438 = some suffix8462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.r.l T5_9.l.r ([0, 159, 83, 83, 159, 83, 159, 159, 83, 159, 83, 159, 159, 83, 83, 159, 83, 159, 159, 159, 83, 159, 83, 159] ++ tail) = some tail from by
      intro tail
      rfl) suffix8462
  | decide +kernel

theorem ok_root_10_11_9_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.r.r T5_9.l.l suffix8462 = some suffix8493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.r.r T5_9.l.l ([0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix8493
  | decide +kernel

theorem ok_root_10_11_9_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.r.r T5_9.l.r suffix8493 = some suffix8504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.r.r T5_9.l.r ([0, 83, 83, 83, 83, 83, 83, 17, 83, 159, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix8504
  | decide +kernel

theorem ok_root_10_11_9_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.r.l T5_9.l.l suffix8504 = some suffix8526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.r.l T5_9.l.l ([0, 6020605308229258, 159, 159, 203075397930169386, 159, 17, 159, 159, 17, 6512971357919154, 17, 159, 159, 911, 17, 6407401145645026, 17, 6354572972423290, 159, 5488510693619330, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix8526
  | decide +kernel

theorem ok_root_10_11_9_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.r.l T5_9.l.r suffix8526 = some suffix8527 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.r.l T5_9.l.r ([707073282242533946] ++ tail) = some tail from by
      intro tail
      rfl) suffix8527
  | decide +kernel

theorem ok_root_10_11_9_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.r.r T5_9.l.l suffix8527 = some suffix8528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.r.r T5_9.l.l ([1360095048879019730] ++ tail) = some tail from by
      intro tail
      rfl) suffix8528
  | decide +kernel

theorem ok_root_10_11_9_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.r.r T5_9.l.r suffix8528 = some suffix8528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.r.r T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8528
  | decide +kernel

theorem ok_root_10_11_9_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.r.l T5_9.l.l suffix8528 = some suffix8561 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.r.l T5_9.l.l ([0, 159, 159, 83, 159, 83, 83, 83, 83, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 83, 159, 83, 83, 83, 83, 159, 159, 911, 159, 159, 159, 159, 159] ++ tail) = some tail from by
      intro tail
      rfl) suffix8561
  | decide +kernel

theorem ok_root_10_11_9_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.r.l T5_9.l.r suffix8561 = some suffix8579 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.r.l T5_9.l.r ([0, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 83, 159, 159, 159, 159, 159, 159] ++ tail) = some tail from by
      intro tail
      rfl) suffix8579
  | decide +kernel

theorem ok_root_10_11_9_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.r.r T5_9.l.l suffix8579 = some suffix8604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.r.r T5_9.l.l ([0, 83, 17, 83, 83, 83, 83, 17, 407, 159, 17, 83, 17, 17, 83, 83, 83, 83, 911, 17, 17, 83, 159, 3616405838104413290, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix8604
  | decide +kernel

theorem ok_root_10_11_9_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.r.r T5_9.l.r suffix8604 = some suffix8611 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.r.r T5_9.l.r ([0, 83, 17, 83, 159, 83, 159] ++ tail) = some tail from by
      intro tail
      rfl) suffix8611
  | decide +kernel

theorem ok_root_10_11_9_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.r.l T5_9.l.l suffix8611 = some suffix8634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.r.l T5_9.l.l ([0, 7058165450913874, 6653717318874914, 911, 7278067289897330, 911, 6609856857044898, 911, 6574552548751186, 911, 7172479914523050, 911, 6477881215195114, 911, 9, 911, 7198928264517938, 7321884789455162, 6970187416352834, 911, 9, 911, 7110924476864882] ++ tail) = some tail from by
      intro tail
      rfl) suffix8634
  | decide +kernel

theorem ok_root_10_11_9_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.r.l T5_9.l.r suffix8634 = some suffix8635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.r.l T5_9.l.r ([754004894917540618] ++ tail) = some tail from by
      intro tail
      rfl) suffix8635
  | decide +kernel

theorem ok_root_10_11_9_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.r.r T5_9.l.l suffix8635 = some suffix8646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.r.r T5_9.l.l ([0, 59765051594077386, 104717484933739802, 17, 911, 77484781071201642, 17, 6442825801275082, 911, 6249303148083082, 356435279487005810] ++ tail) = some tail from by
      intro tail
      rfl) suffix8646
  | decide +kernel

theorem ok_root_10_11_9_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.r.r T5_9.l.r suffix8646 = some suffix8647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.r.r T5_9.l.r ([1224987754433697938] ++ tail) = some tail from by
      intro tail
      rfl) suffix8647
  | decide +kernel

theorem ok_root_10_11_9_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.l T3_10.l.r T4_11.r.l T5_9.l.l suffix8647 = some suffix8680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.l T3_10.l.r T4_11.r.l T5_9.l.l ([0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 159, 83, 83, 83, 83, 83, 83, 911, 9, 83, 3230030584459545522, 83, 83, 83, 83, 911, 911, 911, 911, 83, 159, 83, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix8680
  | decide +kernel

theorem ok_root_10_11_9_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.l T3_10.l.r T4_11.r.l T5_9.l.r suffix8680 = some suffix8704 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.l T3_10.l.r T4_11.r.l T5_9.l.r ([0, 159, 3724863112481380994, 83, 159, 83, 4265536247359404614, 159, 159, 159, 159, 83, 159, 9, 9, 9, 83, 9, 9, 3274652417037495662, 159, 159, 3756823106591632718, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix8704
  | decide +kernel

theorem ok_root_10_11_9_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.l T3_10.l.r T4_11.r.r T5_9.l.l suffix8704 = some suffix8737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.l T3_10.l.r T4_11.r.r T5_9.l.l ([0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 3364839828730968598, 3004868518799943722, 3333279447550179482, 83, 83, 83, 83, 911, 911, 911, 3332800060514073086, 83, 83, 83, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix8737
  | decide +kernel

theorem ok_root_10_11_9_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.l T3_10.l.r T4_11.r.r T5_9.l.r suffix8737 = some suffix8758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.l T3_10.l.r T4_11.r.r T5_9.l.r ([0, 3931650918975838494, 83, 4607326515173370138, 83, 3598383992868903498, 17, 83, 4341477347034696278, 83, 17, 3792237542898543302, 83, 4609286034512682358, 83, 3575866389365341250, 17, 83, 4359549233177721938, 83, 4282931149008702054] ++ tail) = some tail from by
      intro tail
      rfl) suffix8758
  | decide +kernel

theorem ok_root_10_11_9_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.r T3_10.l.l T4_11.r.l T5_9.l.l suffix8758 = some suffix8782 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.r T3_10.l.l T4_11.r.l T5_9.l.l ([0, 6935003069339810, 6486583087290250, 911, 7075680033855994, 911, 6328304801560642, 6864608622442714, 6381012875024322, 911, 6961270795663946, 911, 6161127620343978, 7286683279407458, 6917393720260730, 911, 7594442885462810, 911, 7014124587801034, 6847007854901434, 911, 7532810163452786, 911, 6899706742889010] ++ tail) = some tail from by
      intro tail
      rfl) suffix8782
  | decide +kernel

theorem ok_root_10_11_9_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.r T3_10.l.l T4_11.r.l T5_9.l.r suffix8782 = some suffix8783 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.r T3_10.l.l T4_11.r.l T5_9.l.r ([41534726057426462] ++ tail) = some tail from by
      intro tail
      rfl) suffix8783
  | decide +kernel

theorem ok_root_10_11_9_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.r T3_10.l.l T4_11.r.r T5_9.l.l suffix8783 = some suffix8802 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.r T3_10.l.l T4_11.r.r T5_9.l.l ([0, 17, 911, 17, 17, 17, 911, 17, 17, 6381064397944650, 911, 6082125975238650, 911, 17, 17, 911, 5888551941789810, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix8802
  | decide +kernel

theorem ok_root_10_11_9_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.r T3_10.l.l T4_11.r.r T5_9.l.r suffix8802 = some suffix8803 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.r T3_10.l.l T4_11.r.r T5_9.l.r ([1432152564860885482] ++ tail) = some tail from by
      intro tail
      rfl) suffix8803
  | decide +kernel

theorem ok_root_10_11_9_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.r T3_10.l.r T4_11.r.l T5_9.l.l suffix8803 = some suffix8836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.r T3_10.l.r T4_11.r.l T5_9.l.l ([0, 159, 159, 911, 159, 83, 159, 83, 83, 911, 159, 911, 911, 159, 159, 407, 159, 911, 911, 911, 911, 911, 159, 83, 911, 911, 911, 911, 911, 911, 159, 911, 911] ++ tail) = some tail from by
      intro tail
      rfl) suffix8836
  | decide +kernel

theorem ok_root_10_11_9_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.r T3_10.l.r T4_11.r.l T5_9.l.r suffix8836 = some suffix8859 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.r T3_10.l.r T4_11.r.l T5_9.l.r ([0, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 1115734165936426230, 3116617063861878738, 159, 159, 159, 159, 1106709245646589350, 2729500482260783102, 159, 159, 159] ++ tail) = some tail from by
      intro tail
      rfl) suffix8859
  | decide +kernel

theorem ok_root_10_11_9_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.r T3_10.l.r T4_11.r.r T5_9.l.l suffix8859 = some suffix8892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.r T3_10.l.r T4_11.r.r T5_9.l.l ([0, 911, 911, 911, 17, 83, 83, 83, 83, 911, 2778728243042577554, 911, 17, 911, 911, 911, 3301145813251386026, 911, 911, 911, 3093981273318370134, 83, 83, 83, 83, 911, 911, 911, 2810253981674949754, 911, 911, 911, 911] ++ tail) = some tail from by
      intro tail
      rfl) suffix8892
  | decide +kernel

theorem ok_root_10_11_9_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.r T3_10.l.r T4_11.r.r T5_9.l.r suffix8892 = some suffix8914 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.r T3_10.l.r T4_11.r.r T5_9.l.r ([0, 17, 83, 159, 83, 17, 17, 159, 159, 17, 184867440298032366, 17, 3868599540791545310, 3994699982327594378, 3814556633675803502, 17, 725087491253108158, 17, 3440757044030828298, 4608449449269362406, 3467778981642493070, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix8914
  | decide +kernel

theorem ok_root_10_11_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_10.l.v).add T4_11.r.v).add T5_9.l.v) T1_7.l T2_5.r T3_10.l T4_11.r T5_9.l suffix8376 = some suffix8914 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_5.r T3_10.l T4_11.r T5_9.l suffix8377 = some suffix8914
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8611)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8504)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8405)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8403)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8402)
            · exact ok_root_10_11_9_b10_b0
            · exact ok_root_10_11_9_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8404)
            · exact ok_root_10_11_9_b10_b2
            · exact ok_root_10_11_9_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8462)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8438)
            · exact ok_root_10_11_9_b10_b4
            · exact ok_root_10_11_9_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8493)
            · exact ok_root_10_11_9_b10_b6
            · exact ok_root_10_11_9_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8528)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8527)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8526)
            · exact ok_root_10_11_9_b10_b8
            · exact ok_root_10_11_9_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8528)
            · exact ok_root_10_11_9_b10_b10
            · exact ok_root_10_11_9_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8579)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8561)
            · exact ok_root_10_11_9_b10_b12
            · exact ok_root_10_11_9_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8604)
            · exact ok_root_10_11_9_b10_b14
            · exact ok_root_10_11_9_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8758)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8647)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8635)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8634)
            · exact ok_root_10_11_9_b10_b16
            · exact ok_root_10_11_9_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8646)
            · exact ok_root_10_11_9_b10_b18
            · exact ok_root_10_11_9_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8704)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8680)
            · exact ok_root_10_11_9_b10_b20
            · exact ok_root_10_11_9_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8737)
            · exact ok_root_10_11_9_b10_b22
            · exact ok_root_10_11_9_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8803)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8783)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8782)
            · exact ok_root_10_11_9_b10_b24
            · exact ok_root_10_11_9_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8802)
            · exact ok_root_10_11_9_b10_b26
            · exact ok_root_10_11_9_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8859)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8836)
            · exact ok_root_10_11_9_b10_b28
            · exact ok_root_10_11_9_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8892)
            · exact ok_root_10_11_9_b10_b30
            · exact ok_root_10_11_9_b10_b31

theorem ok_root_10_11_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_10.l.v).add T4_11.r.v).add T5_9.r.v) T1_7.l T2_5.r T3_10.l T4_11.r T5_9.r suffix8914 = some suffix8921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_10.l.v).add T4_11.r.v).add T5_9.r.v) T1_7.l T2_5.r T3_10.l T4_11.r T5_9.r ([0, 4264915212989738214, 17, 3370770349147786750, 4192857929048501210, 3482735173653368830, 3742497451670334598] ++ tail) = some tail from by
      intro tail
      rfl) suffix8921
  | decide +kernel

theorem ok_root_10_11_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_10.r.v).add T4_11.l.v).add T5_9.l.v) T1_7.l T2_5.r T3_10.r T4_11.l T5_9.l suffix8921 = some suffix9138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_10.r.v).add T4_11.l.v).add T5_9.l.v) T1_7.l T2_5.r T3_10.r T4_11.l T5_9.l ([0, 4232719574833659902, 4331517265872760798, 0, 83, 83, 83, 83, 83, 159, 83, 83, 83, 159, 83, 83, 159, 159, 83, 83, 83, 159, 83, 83, 83, 159, 83, 83, 159, 159, 83, 83, 159, 159, 83, 83, 0, 159, 83, 159, 159, 83, 159, 159, 159, 159, 159, 159, 159, 159, 83, 159, 159, 83, 159, 159, 159, 159, 159, 159, 159, 4376267390511111486, 4331099452733275478, 4610041309993352122, 4609926866118868030, 0, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 3880519587511701174, 0, 159, 159, 83, 159, 159, 159, 83, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 83, 159, 159, 159, 83, 159, 159, 159, 159, 159, 159, 159, 159, 159, 0, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 4015609984909769942, 13, 4294525299003726878, 4231351758792637518, 3363429111871712934, 9, 0, 159, 159, 83, 83, 159, 159, 83, 83, 159, 159, 83, 83, 159, 159, 83, 83, 9, 83, 9, 9, 9, 83, 9, 9, 159, 911, 159, 3899946050097807358, 159, 4296077910793527158, 159, 4178272360262909846, 4493963512250654654, 4610560356010573286, 4610428328527445582, 3520948910393683966, 0, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 3012631937074274222, 159, 159, 159, 3944893939580182526, 159, 911, 159, 3093696541472210942, 159, 911, 159, 3998857824410312702, 159, 4187683553817091822, 159, 4105796480140206078, 4106139373614554774, 4376056284597075430, 4321854759277075958] ++ tail) = some tail from by
      intro tail
      rfl) suffix9138
  | decide +kernel

theorem ok_root_10_11_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_10.r.v).add T4_11.l.v).add T5_9.r.v) T1_7.l T2_5.r T3_10.r T4_11.l T5_9.r suffix9138 = some suffix9139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_10.r.v).add T4_11.l.v).add T5_9.r.v) T1_7.l T2_5.r T3_10.r T4_11.l T5_9.r ([4028201847846390998] ++ tail) = some tail from by
      intro tail
      rfl) suffix9139
  | decide +kernel

theorem ok_root_10_11_9_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.l T3_10.r.l T4_11.r.l T5_9.l.l suffix9140 = some suffix9173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.l T3_10.r.l T4_11.r.l T5_9.l.l ([0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix9173
  | decide +kernel

theorem ok_root_10_11_9_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.l T3_10.r.l T4_11.r.l T5_9.l.r suffix9173 = some suffix9206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.l T3_10.r.l T4_11.r.l T5_9.l.r ([0, 83, 159, 83, 83, 83, 159, 83, 83, 83, 159, 83, 83, 83, 159, 83, 83, 83, 159, 83, 83, 83, 83, 83, 83, 83, 159, 83, 83, 83, 159, 83, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix9206
  | decide +kernel

theorem ok_root_10_11_9_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.l T3_10.r.l T4_11.r.r T5_9.l.l suffix9206 = some suffix9239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.l T3_10.r.l T4_11.r.r T5_9.l.l ([0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix9239
  | decide +kernel

theorem ok_root_10_11_9_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.l T3_10.r.l T4_11.r.r T5_9.l.r suffix9239 = some suffix9263 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.l T3_10.r.l T4_11.r.r T5_9.l.r ([0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix9263
  | decide +kernel

theorem ok_root_10_11_9_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.l T3_10.r.r T4_11.r.l T5_9.l.l suffix9263 = some suffix9264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.l T3_10.r.r T4_11.r.l T5_9.l.l ([4609461223783143826] ++ tail) = some tail from by
      intro tail
      rfl) suffix9264
  | decide +kernel

theorem ok_root_10_11_9_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.l T3_10.r.r T4_11.r.l T5_9.l.r suffix9264 = some suffix9265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.l T3_10.r.r T4_11.r.l T5_9.l.r ([4609320365876558386] ++ tail) = some tail from by
      intro tail
      rfl) suffix9265
  | decide +kernel

theorem ok_root_10_11_9_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.l T3_10.r.r T4_11.r.r T5_9.l.l suffix9265 = some suffix9266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.l T3_10.r.r T4_11.r.r T5_9.l.l ([4608925092138252218] ++ tail) = some tail from by
      intro tail
      rfl) suffix9266
  | decide +kernel

theorem ok_root_10_11_9_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.l T3_10.r.r T4_11.r.r T5_9.l.r suffix9266 = some suffix9267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.l T3_10.r.r T4_11.r.r T5_9.l.r ([4608731474907920466] ++ tail) = some tail from by
      intro tail
      rfl) suffix9267
  | decide +kernel

theorem ok_root_10_11_9_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.r T3_10.r.l T4_11.r.l T5_9.l.l suffix9267 = some suffix9300 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.r T3_10.r.l T4_11.r.l T5_9.l.l ([0, 83, 83, 83, 83, 83, 83, 83, 83, 159, 159, 83, 83, 159, 159, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 159, 159, 83, 83, 83, 159, 83, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix9300
  | decide +kernel

theorem ok_root_10_11_9_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.r T3_10.r.l T4_11.r.l T5_9.l.r suffix9300 = some suffix9332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.r T3_10.r.l T4_11.r.l T5_9.l.r ([0, 159, 159, 83, 159, 83, 159, 83, 159, 159, 159, 159, 159, 159, 159, 159, 83, 159, 83, 159, 83, 159, 83, 83, 159, 159, 159, 159, 159, 159, 83, 159] ++ tail) = some tail from by
      intro tail
      rfl) suffix9332
  | decide +kernel

theorem ok_root_10_11_9_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.r T3_10.r.l T4_11.r.r T5_9.l.l suffix9332 = some suffix9365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.r T3_10.r.l T4_11.r.r T5_9.l.l ([0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix9365
  | decide +kernel

theorem ok_root_10_11_9_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.r T3_10.r.l T4_11.r.r T5_9.l.r suffix9365 = some suffix9391 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.r T3_10.r.l T4_11.r.r T5_9.l.r ([0, 83, 159, 83, 83, 83, 83, 159, 83, 159, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 159, 83, 83, 159, 83, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix9391
  | decide +kernel

theorem ok_root_10_11_9_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.r T3_10.r.r T4_11.r.l T5_9.l.l suffix9391 = some suffix9392 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.r T3_10.r.r T4_11.r.l T5_9.l.l ([4609284829744757466] ++ tail) = some tail from by
      intro tail
      rfl) suffix9392
  | decide +kernel

theorem ok_root_10_11_9_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.r T3_10.r.r T4_11.r.l T5_9.l.r suffix9392 = some suffix9393 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.r T3_10.r.r T4_11.r.l T5_9.l.r ([4609135192958565218] ++ tail) = some tail from by
      intro tail
      rfl) suffix9393
  | decide +kernel

theorem ok_root_10_11_9_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.r T3_10.r.r T4_11.r.r T5_9.l.l suffix9393 = some suffix9394 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.r T3_10.r.r T4_11.r.r T5_9.l.l ([4608766341749995794] ++ tail) = some tail from by
      intro tail
      rfl) suffix9394
  | decide +kernel

theorem ok_root_10_11_9_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.r T3_10.r.r T4_11.r.r T5_9.l.r suffix9394 = some suffix9395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.r T3_10.r.r T4_11.r.r T5_9.l.r ([4608563928447613346] ++ tail) = some tail from by
      intro tail
      rfl) suffix9395
  | decide +kernel

theorem ok_root_10_11_9_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.l T3_10.r.l T4_11.r.l T5_9.l.l suffix9395 = some suffix9428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.l T3_10.r.l T4_11.r.l T5_9.l.l ([0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix9428
  | decide +kernel

theorem ok_root_10_11_9_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.l T3_10.r.l T4_11.r.l T5_9.l.r suffix9428 = some suffix9460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.l T3_10.r.l T4_11.r.l T5_9.l.r ([0, 83, 159, 83, 83, 83, 159, 83, 83, 83, 159, 83, 83, 83, 159, 83, 83, 83, 83, 9, 83, 9, 83, 83, 159, 159, 83, 159, 83, 159, 83, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix9460
  | decide +kernel

theorem ok_root_10_11_9_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.l T3_10.r.l T4_11.r.r T5_9.l.l suffix9460 = some suffix9493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.l T3_10.r.l T4_11.r.r T5_9.l.l ([0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix9493
  | decide +kernel

theorem ok_root_10_11_9_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.l T3_10.r.l T4_11.r.r T5_9.l.r suffix9493 = some suffix9526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.l T3_10.r.l T4_11.r.r T5_9.l.r ([0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix9526
  | decide +kernel

theorem ok_root_10_11_9_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.l T3_10.r.r T4_11.r.l T5_9.l.l suffix9526 = some suffix9527 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.l T3_10.r.r T4_11.r.l T5_9.l.l ([4609918637187423138] ++ tail) = some tail from by
      intro tail
      rfl) suffix9527
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_05
