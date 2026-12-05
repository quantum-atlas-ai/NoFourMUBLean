import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_03.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_3_6_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.l.r T4_3.r.r T5_6.r.l suffix1359 = some suffix1360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.l.r T4_3.r.r T5_6.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1360
  | decide +kernel

theorem ok_root_2_3_6_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.l.r T4_3.r.r T5_6.r.r suffix1360 = some suffix1380 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.l.r T4_3.r.r T5_6.r.r ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix1380
  | decide +kernel

theorem ok_root_2_3_6_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.l.l T4_3.r.l T5_6.r.l suffix1380 = some suffix1381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.l.l T4_3.r.l T5_6.r.l ([8346009630537362] ++ tail) = some tail from by
      intro tail
      rfl) suffix1381
  | decide +kernel

theorem ok_root_2_3_6_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.l.l T4_3.r.l T5_6.r.r suffix1381 = some suffix1414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.l.l T4_3.r.l T5_6.r.r ([0, 583491702677839710, 1569243305194036446, 7795583641329542, 1115205725681884334, 263, 263, 263, 263, 1015863200215735894, 1893589975698512926, 467153460307959494, 9, 263, 263, 263, 263, 8043537221411222, 592891398799437946, 8178058579160326, 318457114732818746, 7617287151686274, 524928841153831110, 7809954976801706, 263, 422536902597136942, 2002054144092830146, 8564280077581678, 1714829816786352170, 219, 979998501994668430, 8192289181709174, 642535791902638674] ++ tail) = some tail from by
      intro tail
      rfl) suffix1414
  | decide +kernel

theorem ok_root_2_3_6_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.l.l T4_3.r.r T5_6.r.l suffix1414 = some suffix1415 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.l.l T4_3.r.r T5_6.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1415
  | decide +kernel

theorem ok_root_2_3_6_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.l.l T4_3.r.r T5_6.r.r suffix1415 = some suffix1416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.l.l T4_3.r.r T5_6.r.r ([8077209941767174] ++ tail) = some tail from by
      intro tail
      rfl) suffix1416
  | decide +kernel

theorem ok_root_2_3_6_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.l.r T4_3.r.l T5_6.r.l suffix1416 = some suffix1449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.l.r T4_3.r.l T5_6.r.l ([0, 263, 263, 263, 263, 263, 263, 263, 263, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 21, 263, 219, 219, 21, 263, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix1449
  | decide +kernel

theorem ok_root_2_3_6_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.l.r T4_3.r.l T5_6.r.r suffix1449 = some suffix1482 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.l.r T4_3.r.l T5_6.r.r ([0, 263, 263, 263, 263, 263, 263, 263, 263, 219, 263, 263, 263, 219, 263, 219, 263, 263, 263, 263, 263, 263, 263, 263, 263, 219, 219, 219, 263, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix1482
  | decide +kernel

theorem ok_root_2_3_6_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.l.r T4_3.r.r T5_6.r.l suffix1482 = some suffix1483 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.l.r T4_3.r.r T5_6.r.l ([7629135343324446] ++ tail) = some tail from by
      intro tail
      rfl) suffix1483
  | decide +kernel

theorem ok_root_2_3_6_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.l.r T4_3.r.r T5_6.r.r suffix1483 = some suffix1516 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.l.r T4_3.r.r T5_6.r.r ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 219, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix1516
  | decide +kernel

theorem ok_root_2_3_6_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.l.l T4_3.r.l T5_6.r.l suffix1516 = some suffix1517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.l.l T4_3.r.l T5_6.r.l ([7638579289099058] ++ tail) = some tail from by
      intro tail
      rfl) suffix1517
  | decide +kernel

theorem ok_root_2_3_6_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.l.l T4_3.r.l T5_6.r.r suffix1517 = some suffix1518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.l.l T4_3.r.l T5_6.r.r ([70883312786433450] ++ tail) = some tail from by
      intro tail
      rfl) suffix1518
  | decide +kernel

theorem ok_root_2_3_6_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.l.l T4_3.r.r T5_6.r.l suffix1518 = some suffix1519 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.l.l T4_3.r.r T5_6.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1519
  | decide +kernel

theorem ok_root_2_3_6_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.l.l T4_3.r.r T5_6.r.r suffix1519 = some suffix1520 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.l.l T4_3.r.r T5_6.r.r ([8530751832933674] ++ tail) = some tail from by
      intro tail
      rfl) suffix1520
  | decide +kernel

theorem ok_root_2_3_6_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.l.r T4_3.r.l T5_6.r.l suffix1520 = some suffix1521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.l.r T4_3.r.l T5_6.r.l ([7480498257382406] ++ tail) = some tail from by
      intro tail
      rfl) suffix1521
  | decide +kernel

theorem ok_root_2_3_6_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.l.r T4_3.r.l T5_6.r.r suffix1521 = some suffix1522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.l.r T4_3.r.l T5_6.r.r ([587807710174208718] ++ tail) = some tail from by
      intro tail
      rfl) suffix1522
  | decide +kernel

theorem ok_root_2_3_6_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.l.r T4_3.r.r T5_6.r.l suffix1522 = some suffix1523 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.l.r T4_3.r.r T5_6.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1523
  | decide +kernel

theorem ok_root_2_3_6_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.l.r T4_3.r.r T5_6.r.r suffix1523 = some suffix1524 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.l.r T4_3.r.r T5_6.r.r ([7409877600310034] ++ tail) = some tail from by
      intro tail
      rfl) suffix1524
  | decide +kernel

theorem ok_root_2_3_6_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.l.l T4_3.r.l T5_6.r.l suffix1524 = some suffix1550 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.l.l T4_3.r.l T5_6.r.l ([0, 21, 7888585291836622, 21, 21, 7594319600496030, 21, 21, 7984964659801414, 8169511057714390, 8503238665661394, 219, 219, 219, 219, 8293213511576154, 7814118448966782, 7941829033339754, 21, 21, 8248795500432314, 8732288601123266, 219, 219, 21, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix1550
  | decide +kernel

theorem ok_root_2_3_6_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.l.l T4_3.r.l T5_6.r.r suffix1550 = some suffix1581 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.l.l T4_3.r.l T5_6.r.r ([0, 66942351630147590, 2111038224920346630, 8819940788447594, 1715867694440333422, 129575245145886946, 759432624566153222, 8161995817742858, 259915240938958854, 328467385999720454, 1048211996821123078, 423334910487283890, 2309972782964154798, 219, 1043418512503377926, 219, 507894313516617734, 423336630568932318, 1, 224466849301378738, 1, 126098951840036354, 602316230751518726, 684229666786545670, 1, 1229479157167100934, 1, 219, 1268761083453870086, 108028321851183110, 832245784775729158] ++ tail) = some tail from by
      intro tail
      rfl) suffix1581
  | decide +kernel

theorem ok_root_2_3_6_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.l.l T4_3.r.r T5_6.r.l suffix1581 = some suffix1582 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.l.l T4_3.r.r T5_6.r.l ([8152133427743330] ++ tail) = some tail from by
      intro tail
      rfl) suffix1582
  | decide +kernel

theorem ok_root_2_3_6_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.l.l T4_3.r.r T5_6.r.r suffix1582 = some suffix1583 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.l.l T4_3.r.r T5_6.r.r ([8693270672830802] ++ tail) = some tail from by
      intro tail
      rfl) suffix1583
  | decide +kernel

theorem ok_root_2_3_6_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.l.r T4_3.r.l T5_6.r.l suffix1583 = some suffix1616 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.l.r T4_3.r.l T5_6.r.l ([0, 219, 219, 21, 7690956188798278, 219, 219, 21, 219, 219, 219, 219, 219, 219, 219, 219, 219, 7629653688839438, 7621192226008166, 21, 7968092657847186, 7462768213101974, 219, 21, 7708981282212958, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix1616
  | decide +kernel

theorem ok_root_2_3_6_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.l.r T4_3.r.l T5_6.r.r suffix1616 = some suffix1649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.l.r T4_3.r.l T5_6.r.r ([0, 516295474351567566, 1011176862218359202, 7770891448668894, 263, 219, 263, 263, 263, 219, 219, 219, 219, 219, 219, 219, 219, 637896776261454090, 2587269293888458886, 116397715423058002, 2092918777715880198, 898595544462166602, 2334549020144604386, 502973161796495826, 1885138331079758846, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix1649
  | decide +kernel

theorem ok_root_2_3_6_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.l.r T4_3.r.r T5_6.r.l suffix1649 = some suffix1650 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.l.r T4_3.r.r T5_6.r.l ([7884238693059442] ++ tail) = some tail from by
      intro tail
      rfl) suffix1650
  | decide +kernel

theorem ok_root_2_3_6_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.l.r T4_3.r.r T5_6.r.r suffix1650 = some suffix1683 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.l.r T4_3.r.r T5_6.r.r ([0, 8257728739126034, 263, 21, 21, 263, 263, 263, 263, 219, 263, 21, 1044831254977815914, 219, 219, 263, 263, 8855827821115322, 1742309997791932822, 21, 21, 62327955521853794, 1444677533713822598, 21, 1165998941901157326, 219, 278448075891507206, 21, 1706860391016706478, 219, 219, 8890488726984890, 1211456369555665598] ++ tail) = some tail from by
      intro tail
      rfl) suffix1683
  | decide +kernel

theorem ok_root_2_3_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.r T2_3.l T3_2.l T4_3.r T5_6.r suffix1293 = some suffix1683 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_3.l T3_2.l T4_3.r T5_6.r suffix1294 = some suffix1683
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1516)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1380)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1325)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1323)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1295)
            · exact ok_root_2_3_6_b19_b0
            · exact ok_root_2_3_6_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1324)
            · exact ok_root_2_3_6_b19_b2
            · exact ok_root_2_3_6_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1359)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1326)
            · exact ok_root_2_3_6_b19_b4
            · exact ok_root_2_3_6_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1360)
            · exact ok_root_2_3_6_b19_b6
            · exact ok_root_2_3_6_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1416)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1381)
            · exact ok_root_2_3_6_b19_b8
            · exact ok_root_2_3_6_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1415)
            · exact ok_root_2_3_6_b19_b10
            · exact ok_root_2_3_6_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1482)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1449)
            · exact ok_root_2_3_6_b19_b12
            · exact ok_root_2_3_6_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1483)
            · exact ok_root_2_3_6_b19_b14
            · exact ok_root_2_3_6_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1524)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1520)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1518)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1517)
            · exact ok_root_2_3_6_b19_b16
            · exact ok_root_2_3_6_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1519)
            · exact ok_root_2_3_6_b19_b18
            · exact ok_root_2_3_6_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1522)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1521)
            · exact ok_root_2_3_6_b19_b20
            · exact ok_root_2_3_6_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1523)
            · exact ok_root_2_3_6_b19_b22
            · exact ok_root_2_3_6_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1583)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1581)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1550)
            · exact ok_root_2_3_6_b19_b24
            · exact ok_root_2_3_6_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1582)
            · exact ok_root_2_3_6_b19_b26
            · exact ok_root_2_3_6_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1649)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1616)
            · exact ok_root_2_3_6_b19_b28
            · exact ok_root_2_3_6_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1650)
            · exact ok_root_2_3_6_b19_b30
            · exact ok_root_2_3_6_b19_b31

theorem ok_root_2_3_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_3.l T3_2.r T4_3.l T5_6.l suffix1683 = some suffix1699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_3.l T3_2.r T4_3.l T5_6.l ([0, 13, 7348256444673542, 7058406189174526, 7163787841908590, 384877222127329278, 7330604455874182, 7014383184920510, 204900233582309374, 13, 7295934478126558, 7410009220197950, 70021294851493670, 7497704034561454, 7287018511527486, 7085025654533926] ++ tail) = some tail from by
      intro tail
      rfl) suffix1699
  | decide +kernel

theorem ok_root_2_3_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.r T2_3.l T3_2.r T4_3.l T5_6.r suffix1699 = some suffix1804 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.r T2_3.l T3_2.r T4_3.l T5_6.r ([0, 13, 13, 456750321189867278, 1595312204332223670, 13, 13, 1244220549631467278, 2261211631063620846, 528693514998341630, 0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 13, 263, 263, 263, 263, 263, 13, 13, 219, 263, 13, 13, 263, 263, 13, 906617702876749782, 2018105211705130438, 13, 529168554258296046, 13, 1244633965195046070, 13, 0, 13, 13, 6856370453737470, 13, 13, 13, 13, 219, 219, 219, 219, 13, 13, 219, 219, 13, 13, 7032394857090782, 13, 13, 13, 222888595233124150, 219, 219, 219, 13, 13, 24879744967118726, 219, 0, 13, 13, 263, 13, 263, 219, 13, 219, 219, 13, 13, 219, 263, 13, 13, 13, 13, 13, 219, 219, 13, 219, 13, 13, 898032715228253638, 2117597819012213490] ++ tail) = some tail from by
      intro tail
      rfl) suffix1804
  | decide +kernel

theorem ok_root_2_3_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_3.l T3_2.r T4_3.r T5_6.l suffix1804 = some suffix1823 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_3.l T3_2.r T4_3.r T5_6.l ([0, 7330672907292126, 21, 7234095882784342, 21, 7453505004015054, 7312986567126646, 21, 7383269127114278, 7154879870439182, 7409584433745390, 7480266144730390, 21, 7567862451309870, 7497712624561510, 7638136731487430, 7515227312655758, 7374790245469702, 7550360136846654] ++ tail) = some tail from by
      intro tail
      rfl) suffix1823
  | decide +kernel

theorem ok_root_2_3_6_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_3.r.l T5_6.r.l suffix1824 = some suffix1825 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_3.r.l T5_6.r.l ([6996902333017750] ++ tail) = some tail from by
      intro tail
      rfl) suffix1825
  | decide +kernel

theorem ok_root_2_3_6_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_3.r.l T5_6.r.r suffix1825 = some suffix1852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_3.r.l T5_6.r.r ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix1852
  | decide +kernel

theorem ok_root_2_3_6_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_3.r.r T5_6.r.l suffix1852 = some suffix1853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_3.r.r T5_6.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1853
  | decide +kernel

theorem ok_root_2_3_6_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_3.r.r T5_6.r.r suffix1853 = some suffix1879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_3.r.r T5_6.r.r ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix1879
  | decide +kernel

theorem ok_root_2_3_6_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_3.r.l T5_6.r.l suffix1879 = some suffix1880 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_3.r.l T5_6.r.l ([6733388309974934] ++ tail) = some tail from by
      intro tail
      rfl) suffix1880
  | decide +kernel

theorem ok_root_2_3_6_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_3.r.l T5_6.r.r suffix1880 = some suffix1881 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_3.r.l T5_6.r.r ([1190274110292831566] ++ tail) = some tail from by
      intro tail
      rfl) suffix1881
  | decide +kernel

theorem ok_root_2_3_6_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_3.r.r T5_6.r.l suffix1881 = some suffix1882 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_3.r.r T5_6.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1882
  | decide +kernel

theorem ok_root_2_3_6_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_3.r.r T5_6.r.r suffix1882 = some suffix1883 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_3.r.r T5_6.r.r ([114767019972201982] ++ tail) = some tail from by
      intro tail
      rfl) suffix1883
  | decide +kernel

theorem ok_root_2_3_6_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_3.r.l T5_6.r.l suffix1883 = some suffix1916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_3.r.l T5_6.r.l ([0, 263, 263, 263, 263, 263, 263, 263, 263, 219, 219, 263, 219, 263, 263, 263, 263, 16021479008489470, 263, 263, 263, 132948089392934910, 263, 7154905401298790, 263, 219, 219, 219, 219, 219, 219, 7145980765163462, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix1916
  | decide +kernel

theorem ok_root_2_3_6_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_3.r.l T5_6.r.r suffix1916 = some suffix1949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_3.r.l T5_6.r.r ([0, 263, 263, 263, 263, 263, 263, 263, 263, 219, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 219, 219, 219, 219, 219, 263, 219, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix1949
  | decide +kernel

theorem ok_root_2_3_6_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_3.r.r T5_6.r.l suffix1949 = some suffix1950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_3.r.r T5_6.r.l ([7418346552577502] ++ tail) = some tail from by
      intro tail
      rfl) suffix1950
  | decide +kernel

theorem ok_root_2_3_6_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_3.r.r T5_6.r.r suffix1950 = some suffix1983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_3.r.r T5_6.r.r ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 219, 263, 263, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix1983
  | decide +kernel

theorem ok_root_2_3_6_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_3.r.l T5_6.r.l suffix1983 = some suffix1984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_3.r.l T5_6.r.l ([231781196979302398] ++ tail) = some tail from by
      intro tail
      rfl) suffix1984
  | decide +kernel

theorem ok_root_2_3_6_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_3.r.l T5_6.r.r suffix1984 = some suffix2014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_3.r.l T5_6.r.r ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix2014
  | decide +kernel

theorem ok_root_2_3_6_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_3.r.r T5_6.r.l suffix2014 = some suffix2015 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_3.r.r T5_6.r.l ([7198765905104550] ++ tail) = some tail from by
      intro tail
      rfl) suffix2015
  | decide +kernel

theorem ok_root_2_3_6_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_3.r.r T5_6.r.r suffix2015 = some suffix2048 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_3.r.r T5_6.r.r ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix2048
  | decide +kernel

theorem ok_root_2_3_6_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_3.r.l T5_6.r.l suffix2048 = some suffix2049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_3.r.l T5_6.r.l ([7296080381398254] ++ tail) = some tail from by
      intro tail
      rfl) suffix2049
  | decide +kernel

theorem ok_root_2_3_6_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_3.r.l T5_6.r.r suffix2049 = some suffix2068 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_3.r.l T5_6.r.r ([0, 13, 13, 263, 263, 263, 263, 263, 263, 263, 263, 263, 13, 13, 1051849469461350930, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2068
  | decide +kernel

theorem ok_root_2_3_6_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_3.r.r T5_6.r.l suffix2068 = some suffix2069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_3.r.r T5_6.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2069
  | decide +kernel

theorem ok_root_2_3_6_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_3.r.r T5_6.r.r suffix2069 = some suffix2070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_3.r.r T5_6.r.r ([6689172894483570] ++ tail) = some tail from by
      intro tail
      rfl) suffix2070
  | decide +kernel

theorem ok_root_2_3_6_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_3.r.l T5_6.r.l suffix2070 = some suffix2071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_3.r.l T5_6.r.l ([313285828088827182] ++ tail) = some tail from by
      intro tail
      rfl) suffix2071
  | decide +kernel

theorem ok_root_2_3_6_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_3.r.l T5_6.r.r suffix2071 = some suffix2072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_3.r.l T5_6.r.r ([1334829102140017330] ++ tail) = some tail from by
      intro tail
      rfl) suffix2072
  | decide +kernel

theorem ok_root_2_3_6_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_3.r.r T5_6.r.l suffix2072 = some suffix2073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_3.r.r T5_6.r.l ([7489250646346934] ++ tail) = some tail from by
      intro tail
      rfl) suffix2073
  | decide +kernel

theorem ok_root_2_3_6_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_3.r.r T5_6.r.r suffix2073 = some suffix2074 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_3.r.r T5_6.r.r ([691588059349494402] ++ tail) = some tail from by
      intro tail
      rfl) suffix2074
  | decide +kernel

theorem ok_root_2_3_6_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_3.r.l T5_6.r.l suffix2074 = some suffix2107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_3.r.l T5_6.r.l ([0, 7155059785412366, 219, 7401032663313974, 263, 7005766453833598, 321853437784067926, 7278101866147478, 263, 219, 219, 219, 219, 219, 219, 219, 219, 7313474898275854, 295262702205726046, 7533042367507806, 7471821467684126, 16171372214726270, 583255575255903542, 7410111561952710, 331440775108201726, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix2107
  | decide +kernel

theorem ok_root_2_3_6_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_3.r.l T5_6.r.r suffix2107 = some suffix2140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_3.r.l T5_6.r.r ([0, 263, 263, 263, 263, 263, 263, 263, 263, 219, 219, 219, 219, 219, 219, 219, 219, 1114442939853474562, 13, 781739122244725410, 263, 13, 13, 997612923094985490, 263, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix2140
  | decide +kernel

theorem ok_root_2_3_6_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_3.r.r T5_6.r.l suffix2140 = some suffix2141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_3.r.r T5_6.r.l ([7664679503604830] ++ tail) = some tail from by
      intro tail
      rfl) suffix2141
  | decide +kernel

theorem ok_root_2_3_6_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_3.r.r T5_6.r.r suffix2141 = some suffix2174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_3.r.r T5_6.r.r ([0, 263, 263, 263, 263, 263, 263, 263, 263, 219, 219, 263, 263, 219, 219, 263, 263, 431029693629610570, 263, 21, 263, 263, 263, 386063902891375242, 263, 219, 219, 219, 263, 219, 219, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix2174
  | decide +kernel

theorem ok_root_2_3_6_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_3.r.l T5_6.r.l suffix2174 = some suffix2175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_3.r.l T5_6.r.l ([6979687110635198] ++ tail) = some tail from by
      intro tail
      rfl) suffix2175
  | decide +kernel

theorem ok_root_2_3_6_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_3.r.l T5_6.r.r suffix2175 = some suffix2204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_3.r.l T5_6.r.r ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 13, 263, 263, 263, 13, 13, 1191047839106042698, 263, 13, 13, 1388661191536266262, 13, 219, 263, 13, 13, 1181776946039000134, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix2204
  | decide +kernel

theorem ok_root_2_3_6_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_3.r.r T5_6.r.l suffix2204 = some suffix2205 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_3.r.r T5_6.r.l ([7453912057728326] ++ tail) = some tail from by
      intro tail
      rfl) suffix2205
  | decide +kernel

theorem ok_root_2_3_6_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_3.r.r T5_6.r.r suffix2205 = some suffix2238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_3.r.r T5_6.r.r ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 925757398678514442, 263, 655945775027514066, 263, 1123713515092921130, 263, 880879543100746482, 263, 263, 263, 263, 263, 880501680467684366, 263, 583703626244680666, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix2238
  | decide +kernel

theorem ok_root_2_3_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.r T2_3.l T3_2.r T4_3.r T5_6.r suffix1823 = some suffix2238 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_3.l T3_2.r T4_3.r T5_6.r suffix1824 = some suffix2238
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2048)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1883)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1879)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1852)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1825)
            · exact ok_root_2_3_6_b23_b0
            · exact ok_root_2_3_6_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1853)
            · exact ok_root_2_3_6_b23_b2
            · exact ok_root_2_3_6_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1881)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1880)
            · exact ok_root_2_3_6_b23_b4
            · exact ok_root_2_3_6_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1882)
            · exact ok_root_2_3_6_b23_b6
            · exact ok_root_2_3_6_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1983)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1949)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1916)
            · exact ok_root_2_3_6_b23_b8
            · exact ok_root_2_3_6_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1950)
            · exact ok_root_2_3_6_b23_b10
            · exact ok_root_2_3_6_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2014)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1984)
            · exact ok_root_2_3_6_b23_b12
            · exact ok_root_2_3_6_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2015)
            · exact ok_root_2_3_6_b23_b14
            · exact ok_root_2_3_6_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2074)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2070)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2068)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2049)
            · exact ok_root_2_3_6_b23_b16
            · exact ok_root_2_3_6_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2069)
            · exact ok_root_2_3_6_b23_b18
            · exact ok_root_2_3_6_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2072)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2071)
            · exact ok_root_2_3_6_b23_b20
            · exact ok_root_2_3_6_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2073)
            · exact ok_root_2_3_6_b23_b22
            · exact ok_root_2_3_6_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2174)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2140)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2107)
            · exact ok_root_2_3_6_b23_b24
            · exact ok_root_2_3_6_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2141)
            · exact ok_root_2_3_6_b23_b26
            · exact ok_root_2_3_6_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2204)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2175)
            · exact ok_root_2_3_6_b23_b28
            · exact ok_root_2_3_6_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2205)
            · exact ok_root_2_3_6_b23_b30
            · exact ok_root_2_3_6_b23_b31

theorem ok_root_2_3_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_3.r T3_2.l T4_3.l T5_6.l suffix2238 = some suffix2431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_3.r T3_2.l T4_3.l T5_6.l ([0, 5, 520565058334367390, 7638034749800022, 7532713812836134, 7374628515561390, 556303816018894694, 7497460268924622, 7269101353467902, 5, 5, 5, 5, 5, 5, 763811686741188254, 7805288989072758, 0, 5, 5, 17, 7541320491605886, 267, 267, 267, 267, 5, 267, 267, 267, 267, 7638321825148486, 17, 7831496661691838, 267, 267, 267, 267, 17, 267, 267, 267, 267, 7822632100850966, 0, 17, 7752108930375366, 7923349293501974, 267, 219, 17, 219, 7984759238549294, 17, 267, 219, 17, 219, 17, 17, 17, 267, 7761136365022670, 17, 219, 17, 17, 267, 267, 17, 219, 7638356210052622, 0, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 7682083339464078, 0, 267, 219, 219, 219, 267, 219, 219, 219, 267, 219, 219, 219, 267, 219, 219, 219, 267, 219, 267, 219, 267, 219, 267, 219, 267, 219, 267, 219, 267, 219, 267, 219, 5, 512344504108326142, 17, 8380686730018166, 7884368219889358, 0, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 7906049198480942, 0, 267, 219, 267, 219, 267, 219, 267, 219, 267, 219, 267, 267, 267, 219, 267, 267, 267, 219, 267, 219, 267, 219, 267, 267, 267, 267, 267, 267, 267, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix2431
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_03
