import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell03_09.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_1_2_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.r.l T5_2.l.r suffix1427 = some suffix1460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.r.l T5_2.l.r ([0, 1039, 1039, 1039, 1039, 1103, 1103, 635, 1039, 1039, 91, 635, 1039, 635, 91, 635, 635, 1039, 1039, 1039, 1039, 1103, 1039, 1103, 1039, 1039, 1039, 1039, 1039, 635, 635, 635, 635] ++ tail) = some tail from by
      intro tail
      rfl) suffix1460
  | decide +kernel

theorem ok_root_8_1_2_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.r.r T5_2.l.l suffix1460 = some suffix1461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.r.r T5_2.l.l ([3827334011590534898] ++ tail) = some tail from by
      intro tail
      rfl) suffix1461
  | decide +kernel

theorem ok_root_8_1_2_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.r.r T5_2.l.r suffix1461 = some suffix1494 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.r.r T5_2.l.r ([0, 4609751177453782418, 1039, 4609847865740641810, 21, 4609689407355799018, 4609100464780518442, 4609803713569146458, 4609373014622078210, 1039, 1039, 4610349130777851938, 1039, 635, 635, 635, 635, 1039, 1039, 4609830376701142170, 1039, 4609636699693655006, 1039, 4609768615193101546, 4609267590539633494, 1039, 1039, 1039, 1039, 635, 635, 635, 635] ++ tail) = some tail from by
      intro tail
      rfl) suffix1494
  | decide +kernel

theorem ok_root_8_1_2_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.r.l T5_2.l.l suffix1494 = some suffix1525 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.r.l T5_2.l.l ([0, 1103, 1103, 1103, 635, 1103, 1103, 1103, 1103, 635, 635, 635, 1103, 635, 635, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 635, 1103, 635, 1103, 635, 1103, 635] ++ tail) = some tail from by
      intro tail
      rfl) suffix1525
  | decide +kernel

theorem ok_root_8_1_2_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.r.l T5_2.l.r suffix1525 = some suffix1558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.r.l T5_2.l.r ([0, 635, 1103, 635, 635, 1103, 1103, 635, 635, 635, 91, 635, 635, 635, 635, 635, 635, 1103, 1103, 635, 635, 1103, 1103, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635] ++ tail) = some tail from by
      intro tail
      rfl) suffix1558
  | decide +kernel

theorem ok_root_8_1_2_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.r.r T5_2.l.l suffix1558 = some suffix1559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.r.r T5_2.l.l ([3362983863363176458] ++ tail) = some tail from by
      intro tail
      rfl) suffix1559
  | decide +kernel

theorem ok_root_8_1_2_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.r.r T5_2.l.r suffix1559 = some suffix1590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.r.r T5_2.l.r ([0, 635, 635, 13, 4609337667108365674, 635, 635, 13, 635, 635, 635, 635, 635, 635, 635, 635, 635, 4546647714310727002, 4609214625095238590, 635, 635, 13, 635, 635, 635, 635, 635, 635, 635, 635, 635] ++ tail) = some tail from by
      intro tail
      rfl) suffix1590
  | decide +kernel

theorem ok_root_8_1_2_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.r.l T5_2.l.l suffix1590 = some suffix1591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.r.l T5_2.l.l ([2534085252968484870] ++ tail) = some tail from by
      intro tail
      rfl) suffix1591
  | decide +kernel

theorem ok_root_8_1_2_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.r.l T5_2.l.r suffix1591 = some suffix1592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.r.l T5_2.l.r ([2659140150024736774] ++ tail) = some tail from by
      intro tail
      rfl) suffix1592
  | decide +kernel

theorem ok_root_8_1_2_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.r.r T5_2.l.l suffix1592 = some suffix1593 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.r.r T5_2.l.l ([3700815674876162054] ++ tail) = some tail from by
      intro tail
      rfl) suffix1593
  | decide +kernel

theorem ok_root_8_1_2_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.r.r T5_2.l.r suffix1593 = some suffix1594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.r.r T5_2.l.r ([3416157599570829318] ++ tail) = some tail from by
      intro tail
      rfl) suffix1594
  | decide +kernel

theorem ok_root_8_1_2_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.r.l T5_2.l.l suffix1594 = some suffix1595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.r.l T5_2.l.l ([2056316196751405670] ++ tail) = some tail from by
      intro tail
      rfl) suffix1595
  | decide +kernel

theorem ok_root_8_1_2_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.r.l T5_2.l.r suffix1595 = some suffix1596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.r.l T5_2.l.r ([2343491922967662598] ++ tail) = some tail from by
      intro tail
      rfl) suffix1596
  | decide +kernel

theorem ok_root_8_1_2_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.r.r T5_2.l.l suffix1596 = some suffix1597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.r.r T5_2.l.l ([3236575211355689702] ++ tail) = some tail from by
      intro tail
      rfl) suffix1597
  | decide +kernel

theorem ok_root_8_1_2_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.r.r T5_2.l.r suffix1597 = some suffix1598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.r.r T5_2.l.r ([3424979372710342662] ++ tail) = some tail from by
      intro tail
      rfl) suffix1598
  | decide +kernel

theorem ok_root_8_1_2_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.r.l T5_2.l.l suffix1598 = some suffix1631 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.r.l T5_2.l.l ([0, 1103, 1103, 2652616809230485434, 3382199460052848750, 1103, 1103, 2490486836350027698, 1103, 1103, 1103, 2111824939729472234, 3255615438356202122, 1103, 1103, 1103, 1103, 278315916603316298, 259567315815757106, 1508492415302186706, 1543817800806560150, 5, 1103, 927668646241547906, 1264141539727110814, 800706835990325898, 323220083150535002, 1517104056658102858, 1300957834622478538, 1103, 1103, 1228908856288750186, 873142275481549018] ++ tail) = some tail from by
      intro tail
      rfl) suffix1631
  | decide +kernel

theorem ok_root_8_1_2_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.r.l T5_2.l.r suffix1631 = some suffix1664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.r.l T5_2.l.r ([0, 1103, 1039, 1039, 1039, 1103, 1103, 1103, 1039, 1039, 1039, 1039, 1039, 1103, 1039, 635, 635, 690954227383530006, 1208129330844872710, 2055763868150919174, 1039, 1103, 942245506443112494, 1749307961730928646, 2154016348277354502, 7366045635360338, 1039, 1039, 1039, 1103, 1039, 1103, 1039] ++ tail) = some tail from by
      intro tail
      rfl) suffix1664
  | decide +kernel

theorem ok_root_8_1_2_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.r.r T5_2.l.l suffix1664 = some suffix1665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.r.r T5_2.l.l ([3503796315029873558] ++ tail) = some tail from by
      intro tail
      rfl) suffix1665
  | decide +kernel

theorem ok_root_8_1_2_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.r.r T5_2.l.r suffix1665 = some suffix1698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.r.r T5_2.l.r ([0, 4582694679109189638, 1039, 4609821709579084438, 1039, 4609557603945684998, 1039, 4609733525478384350, 4609118211862634726, 1039, 1039, 1039, 1039, 635, 635, 4610542550343968186, 635, 3461158566049202182, 1039, 1, 1, 3334899283847315462, 3181144110747262982, 4492587347805782022, 1, 1039, 1039, 4610951929069650670, 1039, 3337163532796186638, 1039, 4610881199841952486, 1039] ++ tail) = some tail from by
      intro tail
      rfl) suffix1698
  | decide +kernel

theorem ok_root_8_1_2_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.r.l T5_2.l.l suffix1698 = some suffix1727 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.r.l T5_2.l.l ([0, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 635, 1103, 1103, 1103, 635, 1103, 701969592993445538, 1061110026510267246, 1103, 1103, 1103, 864178816173480602, 1103, 1103, 1103, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix1727
  | decide +kernel

theorem ok_root_8_1_2_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.r.l T5_2.l.r suffix1727 = some suffix1760 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.r.l T5_2.l.r ([0, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 635, 635, 635, 635, 635, 635, 635, 635, 1103, 1103, 1103, 1946661641004756998, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 635, 1103, 1103, 635, 635] ++ tail) = some tail from by
      intro tail
      rfl) suffix1760
  | decide +kernel

theorem ok_root_8_1_2_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.r.r T5_2.l.l suffix1760 = some suffix1761 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.r.r T5_2.l.l ([2940160069522556370] ++ tail) = some tail from by
      intro tail
      rfl) suffix1761
  | decide +kernel

theorem ok_root_8_1_2_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.r.r T5_2.l.r suffix1761 = some suffix1794 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.r.r T5_2.l.r ([0, 4465266262307758270, 4005126058002407462, 4591630934278275910, 4609038823829791054, 4131841560224793110, 635, 4348331001284092954, 4554916274577908198, 635, 635, 635, 635, 635, 635, 635, 635, 3208622366555865094, 3090913677057769478, 4537499846900350982, 4023465885999276038, 3073294213768736774, 3000665616856064006, 4276150262355452198, 3996329724462030926, 635, 635, 4250285349451711430, 635, 635, 635, 635, 635] ++ tail) = some tail from by
      intro tail
      rfl) suffix1794
  | decide +kernel

theorem ok_root_8_1_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_9.r T3_8.r T4_1.r T5_2.l suffix1331 = some suffix1794 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_9.r T3_8.r T4_1.r T5_2.l suffix1332 = some suffix1794
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1590)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1394)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1390)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1388)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1357)
            · exact ok_root_8_1_2_b14_b0
            · exact ok_root_8_1_2_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1389)
            · exact ok_root_8_1_2_b14_b2
            · exact ok_root_8_1_2_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1392)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1391)
            · exact ok_root_8_1_2_b14_b4
            · exact ok_root_8_1_2_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1393)
            · exact ok_root_8_1_2_b14_b6
            · exact ok_root_8_1_2_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1494)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1460)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1427)
            · exact ok_root_8_1_2_b14_b8
            · exact ok_root_8_1_2_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1461)
            · exact ok_root_8_1_2_b14_b10
            · exact ok_root_8_1_2_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1558)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1525)
            · exact ok_root_8_1_2_b14_b12
            · exact ok_root_8_1_2_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1559)
            · exact ok_root_8_1_2_b14_b14
            · exact ok_root_8_1_2_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1598)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1594)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1592)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1591)
            · exact ok_root_8_1_2_b14_b16
            · exact ok_root_8_1_2_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1593)
            · exact ok_root_8_1_2_b14_b18
            · exact ok_root_8_1_2_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1596)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1595)
            · exact ok_root_8_1_2_b14_b20
            · exact ok_root_8_1_2_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1597)
            · exact ok_root_8_1_2_b14_b22
            · exact ok_root_8_1_2_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1698)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1664)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1631)
            · exact ok_root_8_1_2_b14_b24
            · exact ok_root_8_1_2_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1665)
            · exact ok_root_8_1_2_b14_b26
            · exact ok_root_8_1_2_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1760)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1727)
            · exact ok_root_8_1_2_b14_b28
            · exact ok_root_8_1_2_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1761)
            · exact ok_root_8_1_2_b14_b30
            · exact ok_root_8_1_2_b14_b31

theorem ok_root_8_1_2_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.r.l T5_2.r.l suffix1795 = some suffix1796 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.r.l T5_2.r.l ([3473310927597240326] ++ tail) = some tail from by
      intro tail
      rfl) suffix1796
  | decide +kernel

theorem ok_root_8_1_2_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.r.l T5_2.r.r suffix1796 = some suffix1797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.r.l T5_2.r.r ([3423411155839229958] ++ tail) = some tail from by
      intro tail
      rfl) suffix1797
  | decide +kernel

theorem ok_root_8_1_2_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.r.r T5_2.r.l suffix1797 = some suffix1798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.r.r T5_2.r.l ([3996356743597907974] ++ tail) = some tail from by
      intro tail
      rfl) suffix1798
  | decide +kernel

theorem ok_root_8_1_2_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.r.r T5_2.r.r suffix1798 = some suffix1798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.r.r T5_2.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1798
  | decide +kernel

theorem ok_root_8_1_2_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.r.l T5_2.r.l suffix1798 = some suffix1799 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.r.l T5_2.r.l ([3459280756003438750] ++ tail) = some tail from by
      intro tail
      rfl) suffix1799
  | decide +kernel

theorem ok_root_8_1_2_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.r.l T5_2.r.r suffix1799 = some suffix1800 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.r.l T5_2.r.r ([3422874414179065966] ++ tail) = some tail from by
      intro tail
      rfl) suffix1800
  | decide +kernel

theorem ok_root_8_1_2_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.r.r T5_2.r.l suffix1800 = some suffix1801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.r.r T5_2.r.l ([4167167434549502070] ++ tail) = some tail from by
      intro tail
      rfl) suffix1801
  | decide +kernel

theorem ok_root_8_1_2_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.r.r T5_2.r.r suffix1801 = some suffix1801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.r.r T5_2.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1801
  | decide +kernel

theorem ok_root_8_1_2_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.r.l T5_2.r.l suffix1801 = some suffix1834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.r.l T5_2.r.l ([0, 1039, 1039, 1039, 1039, 1039, 3441126290019877158, 1039, 1039, 91, 91, 1039, 1039, 91, 91, 635, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 635, 1039] ++ tail) = some tail from by
      intro tail
      rfl) suffix1834
  | decide +kernel

theorem ok_root_8_1_2_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.r.l T5_2.r.r suffix1834 = some suffix1835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.r.l T5_2.r.r ([3643920583686864902] ++ tail) = some tail from by
      intro tail
      rfl) suffix1835
  | decide +kernel

theorem ok_root_8_1_2_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.r.r T5_2.r.l suffix1835 = some suffix1866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.r.r T5_2.r.l ([0, 1039, 1039, 1039, 1039, 1039, 4608942341432247214, 21, 1039, 1039, 1039, 1039, 635, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 635, 1039, 635, 1039] ++ tail) = some tail from by
      intro tail
      rfl) suffix1866
  | decide +kernel

theorem ok_root_8_1_2_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.r.r T5_2.r.r suffix1866 = some suffix1867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.r.r T5_2.r.r ([4194137470861582342] ++ tail) = some tail from by
      intro tail
      rfl) suffix1867
  | decide +kernel

theorem ok_root_8_1_2_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.r.l T5_2.r.l suffix1867 = some suffix1900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.r.l T5_2.r.l ([0, 1103, 3378040624965271998, 4103717328634323598, 3851278710256624166, 1103, 3323962159165399638, 1103, 3797209023369913014, 91, 91, 635, 1039, 635, 1103, 635, 635, 1103, 2855482803148832878, 1103, 3432330008019173606, 1103, 2783381159926325526, 1103, 3369235546871546246, 635, 1039, 635, 635, 635, 1103, 635, 635] ++ tail) = some tail from by
      intro tail
      rfl) suffix1900
  | decide +kernel

theorem ok_root_8_1_2_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.r.l T5_2.r.r suffix1900 = some suffix1901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.r.l T5_2.r.r ([3481359731172696398] ++ tail) = some tail from by
      intro tail
      rfl) suffix1901
  | decide +kernel

theorem ok_root_8_1_2_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.r.r T5_2.r.l suffix1901 = some suffix1934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.r.r T5_2.r.l ([0, 4599495363640353550, 4256936472987943550, 4608915789986382874, 4599504305762157278, 4518412849312654262, 4211882764269126422, 4608889229958972562, 4563466583801168750, 635, 635, 635, 1039, 635, 635, 635, 635, 4167018300399534494, 3914557708969148750, 4608722422237487670, 4311177503300026798, 635, 3851480822827704806, 4563659883099480782, 4266123798876176966, 635, 635, 635, 635, 635, 635, 635, 635] ++ tail) = some tail from by
      intro tail
      rfl) suffix1934
  | decide +kernel

theorem ok_root_8_1_2_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.r.r T5_2.r.r suffix1934 = some suffix1935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.r.r T5_2.r.r ([4220837573513011454] ++ tail) = some tail from by
      intro tail
      rfl) suffix1935
  | decide +kernel

theorem ok_root_8_1_2_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.r.l T5_2.r.l suffix1935 = some suffix1936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.r.l T5_2.r.l ([2775697608481366022] ++ tail) = some tail from by
      intro tail
      rfl) suffix1936
  | decide +kernel

theorem ok_root_8_1_2_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.r.l T5_2.r.r suffix1936 = some suffix1936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.r.l T5_2.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1936
  | decide +kernel

theorem ok_root_8_1_2_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.r.r T5_2.r.l suffix1936 = some suffix1937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.r.r T5_2.r.l ([3289538450598453254] ++ tail) = some tail from by
      intro tail
      rfl) suffix1937
  | decide +kernel

theorem ok_root_8_1_2_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.r.r T5_2.r.r suffix1937 = some suffix1937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.r.r T5_2.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1937
  | decide +kernel

theorem ok_root_8_1_2_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.r.l T5_2.r.l suffix1937 = some suffix1938 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.r.l T5_2.r.l ([2586110854729814022] ++ tail) = some tail from by
      intro tail
      rfl) suffix1938
  | decide +kernel

theorem ok_root_8_1_2_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.r.l T5_2.r.r suffix1938 = some suffix1938 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.r.l T5_2.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1938
  | decide +kernel

theorem ok_root_8_1_2_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.r.r T5_2.r.l suffix1938 = some suffix1939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.r.r T5_2.r.l ([3289274207408234502] ++ tail) = some tail from by
      intro tail
      rfl) suffix1939
  | decide +kernel

theorem ok_root_8_1_2_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.r.r T5_2.r.r suffix1939 = some suffix1939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.r.r T5_2.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1939
  | decide +kernel

theorem ok_root_8_1_2_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.r.l T5_2.r.l suffix1939 = some suffix1970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.r.l T5_2.r.l ([0, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1531952994822197254, 1, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039] ++ tail) = some tail from by
      intro tail
      rfl) suffix1970
  | decide +kernel

theorem ok_root_8_1_2_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.r.l T5_2.r.r suffix1970 = some suffix1971 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.r.l T5_2.r.r ([2775390209140563974] ++ tail) = some tail from by
      intro tail
      rfl) suffix1971
  | decide +kernel

theorem ok_root_8_1_2_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.r.r T5_2.r.l suffix1971 = some suffix1996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.r.r T5_2.r.l ([0, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 635, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039] ++ tail) = some tail from by
      intro tail
      rfl) suffix1996
  | decide +kernel

theorem ok_root_8_1_2_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.r.r T5_2.r.r suffix1996 = some suffix1997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.r.r T5_2.r.r ([3325338970147315718] ++ tail) = some tail from by
      intro tail
      rfl) suffix1997
  | decide +kernel

theorem ok_root_8_1_2_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.r.l T5_2.r.l suffix1997 = some suffix2030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.r.l T5_2.r.l ([0, 1103, 2261096016775368710, 2892030200154783750, 2927892077606592518, 1103, 2161796948576964614, 1103, 2864709689980796998, 1039, 1039, 635, 1039, 635, 1103, 635, 635, 1324593983933624326, 1747826675673387014, 2234619441553018886, 2414613970459578374, 1103, 1585503652468551686, 2081303548925399046, 2306351674856443910, 1103, 1039, 1039, 1039, 1103, 1103, 635, 1946099120833122310] ++ tail) = some tail from by
      intro tail
      rfl) suffix2030
  | decide +kernel

theorem ok_root_8_1_2_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.r.l T5_2.r.r suffix2030 = some suffix2031 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.r.l T5_2.r.r ([2549695648151633926] ++ tail) = some tail from by
      intro tail
      rfl) suffix2031
  | decide +kernel

theorem ok_root_8_1_2_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.r.r T5_2.r.l suffix2031 = some suffix2064 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.r.r T5_2.r.l ([0, 3680502469741592622, 1039, 4257318901171241150, 3986830712796864638, 3572380791233429750, 3450555298012856510, 4167220400085713278, 3923758224701931806, 635, 635, 635, 635, 635, 635, 635, 635, 3036549785020219398, 1, 3725868216273362950, 1, 2973340983429496838, 2973156531763912710, 3716746521931505710, 3554384242599641094, 635, 1039, 635, 1039, 635, 635, 635, 635] ++ tail) = some tail from by
      intro tail
      rfl) suffix2064
  | decide +kernel

theorem ok_root_8_1_2_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.r.r T5_2.r.r suffix2064 = some suffix2065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.r.r T5_2.r.r ([3298009286158278662] ++ tail) = some tail from by
      intro tail
      rfl) suffix2065
  | decide +kernel

theorem ok_root_8_1_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_9.r T3_8.r T4_1.r T5_2.r suffix1794 = some suffix2065 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_9.r T3_8.r T4_1.r T5_2.r suffix1795 = some suffix2065
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1935)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1801)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1798)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1796)
            · exact ok_root_8_1_2_b15_b0
            · exact ok_root_8_1_2_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1798)
            · exact ok_root_8_1_2_b15_b2
            · exact ok_root_8_1_2_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1800)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1799)
            · exact ok_root_8_1_2_b15_b4
            · exact ok_root_8_1_2_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1801)
            · exact ok_root_8_1_2_b15_b6
            · exact ok_root_8_1_2_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1867)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1835)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1834)
            · exact ok_root_8_1_2_b15_b8
            · exact ok_root_8_1_2_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1866)
            · exact ok_root_8_1_2_b15_b10
            · exact ok_root_8_1_2_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1901)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1900)
            · exact ok_root_8_1_2_b15_b12
            · exact ok_root_8_1_2_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1934)
            · exact ok_root_8_1_2_b15_b14
            · exact ok_root_8_1_2_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1939)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1937)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1936)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1936)
            · exact ok_root_8_1_2_b15_b16
            · exact ok_root_8_1_2_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1937)
            · exact ok_root_8_1_2_b15_b18
            · exact ok_root_8_1_2_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1938)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1938)
            · exact ok_root_8_1_2_b15_b20
            · exact ok_root_8_1_2_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1939)
            · exact ok_root_8_1_2_b15_b22
            · exact ok_root_8_1_2_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1997)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1971)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1970)
            · exact ok_root_8_1_2_b15_b24
            · exact ok_root_8_1_2_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1996)
            · exact ok_root_8_1_2_b15_b26
            · exact ok_root_8_1_2_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2031)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2030)
            · exact ok_root_8_1_2_b15_b28
            · exact ok_root_8_1_2_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2064)
            · exact ok_root_8_1_2_b15_b30
            · exact ok_root_8_1_2_b15_b31

theorem ok_root_8_1_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_9.l T3_8.l T4_1.l T5_2.l suffix2065 = some suffix2065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_9.l T3_8.l T4_1.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2065
  | decide +kernel

theorem ok_root_8_1_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_9.l T3_8.l T4_1.l T5_2.r suffix2065 = some suffix2065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_9.l T3_8.l T4_1.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2065
  | decide +kernel

theorem ok_root_8_1_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_9.l T3_8.l T4_1.r T5_2.l suffix2065 = some suffix2065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_9.l T3_8.l T4_1.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2065
  | decide +kernel

theorem ok_root_8_1_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_9.l T3_8.l T4_1.r T5_2.r suffix2065 = some suffix2065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_9.l T3_8.l T4_1.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2065
  | decide +kernel

theorem ok_root_8_1_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_9.l T3_8.r T4_1.l T5_2.l suffix2065 = some suffix2065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_9.l T3_8.r T4_1.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2065
  | decide +kernel

theorem ok_root_8_1_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_9.l T3_8.r T4_1.l T5_2.r suffix2065 = some suffix2065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_9.l T3_8.r T4_1.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2065
  | decide +kernel

theorem ok_root_8_1_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_9.l T3_8.r T4_1.r T5_2.l suffix2065 = some suffix2066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_9.l T3_8.r T4_1.r T5_2.l ([2560843449372028934] ++ tail) = some tail from by
      intro tail
      rfl) suffix2066
  | decide +kernel

theorem ok_root_8_1_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_9.l T3_8.r T4_1.r T5_2.r suffix2066 = some suffix2066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_9.l T3_8.r T4_1.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2066
  | decide +kernel

theorem ok_root_8_1_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_9.r T3_8.l T4_1.l T5_2.l suffix2066 = some suffix2067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_9.r T3_8.l T4_1.l T5_2.l ([2120094521973567494] ++ tail) = some tail from by
      intro tail
      rfl) suffix2067
  | decide +kernel

theorem ok_root_8_1_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_9.r T3_8.l T4_1.l T5_2.r suffix2067 = some suffix2067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_9.r T3_8.l T4_1.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2067
  | decide +kernel

theorem ok_root_8_1_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_9.r T3_8.l T4_1.r T5_2.l suffix2067 = some suffix2072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_9.r T3_8.l T4_1.r T5_2.l ([0, 1913641052610892454, 2101767794175979526, 3175035100638343294, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2072
  | decide +kernel

theorem ok_root_8_1_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_9.r T3_8.l T4_1.r T5_2.r suffix2072 = some suffix2074 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_9.r T3_8.l T4_1.r T5_2.r ([0, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2074
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_09
