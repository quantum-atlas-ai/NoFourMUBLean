import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_00.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_3_8_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.r.l T5_8.r.r suffix1355 = some suffix1388 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.r.l T5_8.r.r ([0, 111, 1095, 111, 155, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 1095, 111, 1095, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix1388
  | decide +kernel

theorem ok_root_8_3_8_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.r.r T5_8.r.l suffix1388 = some suffix1419 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.r.r T5_8.r.l ([0, 111, 111, 1095, 1095, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 1095, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix1419
  | decide +kernel

theorem ok_root_8_3_8_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.r.r T5_8.r.r suffix1419 = some suffix1452 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.r.r T5_8.r.r ([0, 111, 155, 155, 155, 111, 155, 155, 155, 111, 111, 111, 155, 111, 111, 111, 111, 111, 1095, 1095, 1095, 111, 1095, 1095, 155, 111, 111, 111, 1095, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix1452
  | decide +kernel

theorem ok_root_8_3_8_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_3.r.l T5_8.r.l suffix1452 = some suffix1469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_3.r.l T5_8.r.l ([0, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix1469
  | decide +kernel

theorem ok_root_8_3_8_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_3.r.l T5_8.r.r suffix1469 = some suffix1492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_3.r.l T5_8.r.r ([0, 111, 1095, 1095, 1095, 111, 111, 111, 111, 111, 111, 111, 111, 1095, 1095, 1095, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix1492
  | decide +kernel

theorem ok_root_8_3_8_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_3.r.r T5_8.r.l suffix1492 = some suffix1497 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_3.r.r T5_8.r.l ([0, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix1497
  | decide +kernel

theorem ok_root_8_3_8_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_3.r.r T5_8.r.r suffix1497 = some suffix1518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_3.r.r T5_8.r.r ([0, 1095, 1095, 1095, 1095, 111, 1095, 1095, 1095, 111, 936069602272491074, 1, 1589055891842266078, 1095, 111, 1095, 1095, 1095, 111, 111, 1095] ++ tail) = some tail from by
      intro tail
      rfl) suffix1518
  | decide +kernel

theorem ok_root_8_3_8_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_3.r.l T5_8.r.l suffix1518 = some suffix1551 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_3.r.l T5_8.r.l ([0, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix1551
  | decide +kernel

theorem ok_root_8_3_8_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_3.r.l T5_8.r.r suffix1551 = some suffix1584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_3.r.l T5_8.r.r ([0, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix1584
  | decide +kernel

theorem ok_root_8_3_8_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_3.r.r T5_8.r.l suffix1584 = some suffix1613 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_3.r.r T5_8.r.l ([0, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix1613
  | decide +kernel

theorem ok_root_8_3_8_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_3.r.r T5_8.r.r suffix1613 = some suffix1646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_3.r.r T5_8.r.r ([0, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix1646
  | decide +kernel

theorem ok_root_8_3_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_1.l T2_0.l T3_8.r T4_3.r T5_8.r suffix747 = some suffix1646 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_0.l T3_8.r T4_3.r T5_8.r suffix748 = some suffix1646
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1216)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1008)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix876)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix814)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix781)
            · exact ok_root_8_3_8_b7_b0
            · exact ok_root_8_3_8_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix843)
            · exact ok_root_8_3_8_b7_b2
            · exact ok_root_8_3_8_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix942)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix909)
            · exact ok_root_8_3_8_b7_b4
            · exact ok_root_8_3_8_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix975)
            · exact ok_root_8_3_8_b7_b6
            · exact ok_root_8_3_8_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1084)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1058)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1033)
            · exact ok_root_8_3_8_b7_b8
            · exact ok_root_8_3_8_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1059)
            · exact ok_root_8_3_8_b7_b10
            · exact ok_root_8_3_8_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1150)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1117)
            · exact ok_root_8_3_8_b7_b12
            · exact ok_root_8_3_8_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1183)
            · exact ok_root_8_3_8_b7_b14
            · exact ok_root_8_3_8_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1452)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1322)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1280)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1247)
            · exact ok_root_8_3_8_b7_b16
            · exact ok_root_8_3_8_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1291)
            · exact ok_root_8_3_8_b7_b18
            · exact ok_root_8_3_8_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1388)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1355)
            · exact ok_root_8_3_8_b7_b20
            · exact ok_root_8_3_8_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1419)
            · exact ok_root_8_3_8_b7_b22
            · exact ok_root_8_3_8_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1518)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1492)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1469)
            · exact ok_root_8_3_8_b7_b24
            · exact ok_root_8_3_8_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1497)
            · exact ok_root_8_3_8_b7_b26
            · exact ok_root_8_3_8_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1584)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1551)
            · exact ok_root_8_3_8_b7_b28
            · exact ok_root_8_3_8_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1613)
            · exact ok_root_8_3_8_b7_b30
            · exact ok_root_8_3_8_b7_b31

theorem ok_root_8_3_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_1.l T2_0.r T3_8.l T4_3.l T5_8.l suffix1646 = some suffix1647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_1.l T2_0.r T3_8.l T4_3.l T5_8.l ([2424656232861205478] ++ tail) = some tail from by
      intro tail
      rfl) suffix1647
  | decide +kernel

theorem ok_root_8_3_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_1.l T2_0.r T3_8.l T4_3.l T5_8.r suffix1647 = some suffix1648 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_1.l T2_0.r T3_8.l T4_3.l T5_8.r ([970917142287763186] ++ tail) = some tail from by
      intro tail
      rfl) suffix1648
  | decide +kernel

theorem ok_root_8_3_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_1.l T2_0.r T3_8.l T4_3.r T5_8.l suffix1648 = some suffix1648 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_1.l T2_0.r T3_8.l T4_3.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1648
  | decide +kernel

theorem ok_root_8_3_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_1.l T2_0.r T3_8.l T4_3.r T5_8.r suffix1648 = some suffix1649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_1.l T2_0.r T3_8.l T4_3.r T5_8.r ([1759407716523192662] ++ tail) = some tail from by
      intro tail
      rfl) suffix1649
  | decide +kernel

theorem ok_root_8_3_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_1.l T2_0.r T3_8.r T4_3.l T5_8.l suffix1649 = some suffix1652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_1.l T2_0.r T3_8.r T4_3.l T5_8.l ([0, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1652
  | decide +kernel

theorem ok_root_8_3_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_1.l T2_0.r T3_8.r T4_3.l T5_8.r suffix1652 = some suffix1661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_1.l T2_0.r T3_8.r T4_3.l T5_8.r ([0, 13, 13, 13, 21, 13, 21, 434302693563905246, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1661
  | decide +kernel

theorem ok_root_8_3_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_1.l T2_0.r T3_8.r T4_3.r T5_8.l suffix1661 = some suffix1666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_1.l T2_0.r T3_8.r T4_3.r T5_8.l ([0, 3571372094067172834, 4138816653488456294, 3652621605715887038, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1666
  | decide +kernel

theorem ok_root_8_3_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_1.l T2_0.r T3_8.r T4_3.r T5_8.r suffix1666 = some suffix1790 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_1.l T2_0.r T3_8.r T4_3.r T5_8.r ([0, 2460359573327603258, 1200459504021383378, 3280032297368809758, 1804064630024607202, 0, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 0, 111, 13, 111, 111, 1087456268763360162, 111, 111, 111, 111, 111, 111, 111, 0, 111, 111, 111, 227, 111, 111, 111, 111, 111, 0, 2235487008211384226, 1560588843888998626, 2577848326073742754, 1866903798316078914, 111, 1452291578527623650, 227, 227, 111, 111, 111, 1660212882357982802, 111, 111, 111, 111, 111, 111, 111, 227, 1731462064766121882, 2208650575588828142, 494141953121966042, 1, 1363700958940361470, 0, 111, 111, 111, 111, 111, 111, 111, 111, 111, 0, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 0, 111, 111, 111, 111, 111, 111, 111, 111, 0, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 21, 1115286772079318402] ++ tail) = some tail from by
      intro tail
      rfl) suffix1790
  | decide +kernel

theorem ok_root_8_3_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_1.r T2_0.l T3_8.l T4_3.l T5_8.l suffix1790 = some suffix1791 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_1.r T2_0.l T3_8.l T4_3.l T5_8.l ([2254407690113204230] ++ tail) = some tail from by
      intro tail
      rfl) suffix1791
  | decide +kernel

theorem ok_root_8_3_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_1.r T2_0.l T3_8.l T4_3.l T5_8.r suffix1791 = some suffix1792 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_1.r T2_0.l T3_8.l T4_3.l T5_8.r ([117093326282109158] ++ tail) = some tail from by
      intro tail
      rfl) suffix1792
  | decide +kernel

theorem ok_root_8_3_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_1.r T2_0.l T3_8.l T4_3.r T5_8.l suffix1792 = some suffix1792 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_1.r T2_0.l T3_8.l T4_3.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1792
  | decide +kernel

theorem ok_root_8_3_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_1.r T2_0.l T3_8.l T4_3.r T5_8.r suffix1792 = some suffix1793 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_1.r T2_0.l T3_8.l T4_3.r T5_8.r ([1368503481734475782] ++ tail) = some tail from by
      intro tail
      rfl) suffix1793
  | decide +kernel

theorem ok_root_8_3_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_1.r T2_0.l T3_8.r T4_3.l T5_8.l suffix1793 = some suffix1794 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_1.r T2_0.l T3_8.r T4_3.l T5_8.l ([1195890165613932770] ++ tail) = some tail from by
      intro tail
      rfl) suffix1794
  | decide +kernel

theorem ok_root_8_3_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_1.r T2_0.l T3_8.r T4_3.l T5_8.r suffix1794 = some suffix1803 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_1.r T2_0.l T3_8.r T4_3.l T5_8.r ([0, 8803603746395850, 8679409609165290, 656253582437831542, 8450643174833130, 403789045657331538, 21, 385193994763639530, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1803
  | decide +kernel

theorem ok_root_8_3_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_1.r T2_0.l T3_8.r T4_3.r T5_8.l suffix1803 = some suffix1809 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_1.r T2_0.l T3_8.r T4_3.r T5_8.l ([0, 1, 4041261675151487174, 1, 3986590696450834438, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1809
  | decide +kernel

theorem ok_root_8_3_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_1.r T2_0.l T3_8.r T4_3.r T5_8.r suffix1809 = some suffix1933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_1.r T2_0.l T3_8.r T4_3.r T5_8.r ([0, 1413192231092412422, 756603258559676762, 1, 1805939334305714798, 0, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 252199976943051334, 2052166022527205382, 0, 1095, 1095, 1095, 1095, 111, 1095, 1095, 1095, 111, 111, 111, 1095, 111, 111, 111, 111, 1095, 1095, 1095, 1095, 111, 1095, 1095, 111, 111, 111, 1095, 1034542901673308166, 31418946785955846, 1508702445465276878, 0, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 0, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 0, 111, 111, 111, 111, 111, 111, 111, 111, 111, 0, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 882701557405968322, 1796676774028395738, 1418463363827548654, 342270177324402650, 1, 1454658417769374730] ++ tail) = some tail from by
      intro tail
      rfl) suffix1933
  | decide +kernel

theorem ok_root_8_3_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_1.r T2_0.r T3_8.l T4_3.l T5_8.l suffix1933 = some suffix1933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_1.r T2_0.r T3_8.l T4_3.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1933
  | decide +kernel

theorem ok_root_8_3_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_1.r T2_0.r T3_8.l T4_3.l T5_8.r suffix1933 = some suffix1933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_1.r T2_0.r T3_8.l T4_3.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1933
  | decide +kernel

theorem ok_root_8_3_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_1.r T2_0.r T3_8.l T4_3.r T5_8.l suffix1933 = some suffix1933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_1.r T2_0.r T3_8.l T4_3.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1933
  | decide +kernel

theorem ok_root_8_3_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_1.r T2_0.r T3_8.l T4_3.r T5_8.r suffix1933 = some suffix1933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_1.r T2_0.r T3_8.l T4_3.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1933
  | decide +kernel

theorem ok_root_8_3_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_1.r T2_0.r T3_8.r T4_3.l T5_8.l suffix1933 = some suffix1934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_1.r T2_0.r T3_8.r T4_3.l T5_8.l ([871103479544549870] ++ tail) = some tail from by
      intro tail
      rfl) suffix1934
  | decide +kernel

theorem ok_root_8_3_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_1.r T2_0.r T3_8.r T4_3.l T5_8.r suffix1934 = some suffix1935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_1.r T2_0.r T3_8.r T4_3.l T5_8.r ([7388532068688950] ++ tail) = some tail from by
      intro tail
      rfl) suffix1935
  | decide +kernel

theorem ok_root_8_3_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_1.r T2_0.r T3_8.r T4_3.r T5_8.l suffix1935 = some suffix1936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_1.r T2_0.r T3_8.r T4_3.r T5_8.l ([1695331712179429382] ++ tail) = some tail from by
      intro tail
      rfl) suffix1936
  | decide +kernel

theorem ok_root_8_3_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_1.r T2_0.r T3_8.r T4_3.r T5_8.r suffix1936 = some suffix1942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_1.r T2_0.r T3_8.r T4_3.r T5_8.r ([0, 322306242223874054, 7731133020406502, 1258970512309952518, 341102689103425542, 1125896185785168758] ++ tail) = some tail from by
      intro tail
      rfl) suffix1942
  | decide +kernel

theorem ok_root_8_3_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_0.v).add T3_8.v).add T4_3.v).add T5_8.v) T1_1 T2_0 T3_8 T4_3 T5_8 suffix176 = some suffix1942 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_0 T3_8 T4_3 T5_8 suffix177 = some suffix1942
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1790)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1646)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix269)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix230)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix188)
            · exact ok_root_8_3_8_b0
            · exact ok_root_8_3_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix232)
            · exact ok_root_8_3_8_b2
            · exact ok_root_8_3_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix670)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix354)
            · exact ok_root_8_3_8_b4
            · exact ok_root_8_3_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix747)
            · exact ok_root_8_3_8_b6
            · exact ok_root_8_3_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1649)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1648)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1647)
            · exact ok_root_8_3_8_b8
            · exact ok_root_8_3_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1648)
            · exact ok_root_8_3_8_b10
            · exact ok_root_8_3_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1652)
            · exact ok_root_8_3_8_b12
            · exact ok_root_8_3_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1666)
            · exact ok_root_8_3_8_b14
            · exact ok_root_8_3_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1933)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1793)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1792)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1791)
            · exact ok_root_8_3_8_b16
            · exact ok_root_8_3_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1792)
            · exact ok_root_8_3_8_b18
            · exact ok_root_8_3_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1803)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1794)
            · exact ok_root_8_3_8_b20
            · exact ok_root_8_3_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1809)
            · exact ok_root_8_3_8_b22
            · exact ok_root_8_3_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1933)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1933)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1933)
            · exact ok_root_8_3_8_b24
            · exact ok_root_8_3_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1933)
            · exact ok_root_8_3_8_b26
            · exact ok_root_8_3_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1935)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1934)
            · exact ok_root_8_3_8_b28
            · exact ok_root_8_3_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1936)
            · exact ok_root_8_3_8_b30
            · exact ok_root_8_3_8_b31

theorem ok_root_8_3_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.l.v).add T4_3.l.v).add T5_9.l.v) T1_1.l T2_0.l T3_8.l T4_3.l T5_9.l suffix1943 = some suffix1944 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.l.v).add T4_3.l.v).add T5_9.l.v) T1_1.l T2_0.l T3_8.l T4_3.l T5_9.l ([8302301586909546] ++ tail) = some tail from by
      intro tail
      rfl) suffix1944
  | decide +kernel

theorem ok_root_8_3_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.l.v).add T4_3.l.v).add T5_9.r.v) T1_1.l T2_0.l T3_8.l T4_3.l T5_9.r suffix1944 = some suffix1944 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.l.v).add T4_3.l.v).add T5_9.r.v) T1_1.l T2_0.l T3_8.l T4_3.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1944
  | decide +kernel

theorem ok_root_8_3_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.l.v).add T4_3.r.v).add T5_9.l.v) T1_1.l T2_0.l T3_8.l T4_3.r T5_9.l suffix1944 = some suffix1956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.l.v).add T4_3.r.v).add T5_9.l.v) T1_1.l T2_0.l T3_8.l T4_3.r T5_9.l ([0, 8847143153907842, 8635762563185090, 756602529910871290, 162127302048184322, 431482301578500370, 998997118041020082, 207163067064358826, 17, 1026817675448874154, 17, 8732828480460898] ++ tail) = some tail from by
      intro tail
      rfl) suffix1956
  | decide +kernel

theorem ok_root_8_3_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.l.v).add T4_3.r.v).add T5_9.r.v) T1_1.l T2_0.l T3_8.l T4_3.r T5_9.r suffix1956 = some suffix1957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.l.v).add T4_3.r.v).add T5_9.r.v) T1_1.l T2_0.l T3_8.l T4_3.r T5_9.r ([8829190525819362] ++ tail) = some tail from by
      intro tail
      rfl) suffix1957
  | decide +kernel

theorem ok_root_8_3_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.r.v).add T4_3.l.v).add T5_9.l.v) T1_1.l T2_0.l T3_8.r T4_3.l T5_9.l suffix1957 = some suffix1969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.r.v).add T4_3.l.v).add T5_9.l.v) T1_1.l T2_0.l T3_8.r T4_3.l T5_9.l ([0, 21, 8090843380722578, 8204874896788298, 7857773204884702, 21, 21, 21, 8362998773254898, 8195847696829462, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1969
  | decide +kernel

theorem ok_root_8_3_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.r.v).add T4_3.l.v).add T5_9.r.v) T1_1.l T2_0.l T3_8.r T4_3.l T5_9.r suffix1969 = some suffix1970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.r.v).add T4_3.l.v).add T5_9.r.v) T1_1.l T2_0.l T3_8.r T4_3.l T5_9.r ([8108135372057306] ++ tail) = some tail from by
      intro tail
      rfl) suffix1970
  | decide +kernel

theorem ok_root_8_3_9_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.r.l T5_9.l.l suffix1971 = some suffix2004 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.r.l T5_9.l.l ([0, 155, 8389558017002202, 155, 155, 155, 155, 155, 155, 8161494532430594, 8240341919394562, 155, 8442583079721522, 155, 8152321144564626, 155, 155, 1095, 1095, 155, 1095, 155, 1095, 155, 155, 1095, 8415937655884458, 1095, 1095, 1095, 21, 155, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix2004
  | decide +kernel

theorem ok_root_8_3_9_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.r.l T5_9.l.r suffix2004 = some suffix2005 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.r.l T5_9.l.r ([8459720883669666] ++ tail) = some tail from by
      intro tail
      rfl) suffix2005
  | decide +kernel

theorem ok_root_8_3_9_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.r.r T5_9.l.l suffix2005 = some suffix2038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.r.r T5_9.l.l ([0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 1095, 155, 504400607491004026, 155, 155, 155, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix2038
  | decide +kernel

theorem ok_root_8_3_9_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.r.r T5_9.l.r suffix2038 = some suffix2039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.r.r T5_9.l.r ([8881589504399714] ++ tail) = some tail from by
      intro tail
      rfl) suffix2039
  | decide +kernel

theorem ok_root_8_3_9_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.r.l T5_9.l.l suffix2039 = some suffix2072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.r.l T5_9.l.l ([0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 21, 155, 155, 155, 21, 155, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix2072
  | decide +kernel

theorem ok_root_8_3_9_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.r.l T5_9.l.r suffix2072 = some suffix2073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.r.l T5_9.l.r ([8301340071889802] ++ tail) = some tail from by
      intro tail
      rfl) suffix2073
  | decide +kernel

theorem ok_root_8_3_9_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.r.r T5_9.l.l suffix2073 = some suffix2106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.r.r T5_9.l.l ([0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix2106
  | decide +kernel

theorem ok_root_8_3_9_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.r.r T5_9.l.r suffix2106 = some suffix2139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.r.r T5_9.l.r ([0, 155, 683, 155, 155, 155, 155, 155, 155, 155, 8415706012740322, 155, 683, 155, 8345311695670106, 155, 155, 155, 683, 155, 683, 155, 683, 155, 155, 155, 8582531363130002, 155, 683, 155, 8512128451930890, 155, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix2139
  | decide +kernel

theorem ok_root_8_3_9_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.r.l T5_9.l.l suffix2139 = some suffix2140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.r.l T5_9.l.l ([8179112605702778] ++ tail) = some tail from by
      intro tail
      rfl) suffix2140
  | decide +kernel

theorem ok_root_8_3_9_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.r.l T5_9.l.r suffix2140 = some suffix2141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.r.l T5_9.l.r ([8240256229706450] ++ tail) = some tail from by
      intro tail
      rfl) suffix2141
  | decide +kernel

theorem ok_root_8_3_9_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.r.r T5_9.l.l suffix2141 = some suffix2142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.r.r T5_9.l.l ([467765833108142066] ++ tail) = some tail from by
      intro tail
      rfl) suffix2142
  | decide +kernel

theorem ok_root_8_3_9_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.r.r T5_9.l.r suffix2142 = some suffix2143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.r.r T5_9.l.r ([8556743436335570] ++ tail) = some tail from by
      intro tail
      rfl) suffix2143
  | decide +kernel

theorem ok_root_8_3_9_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.r.l T5_9.l.l suffix2143 = some suffix2144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.r.l T5_9.l.l ([7906331254606778] ++ tail) = some tail from by
      intro tail
      rfl) suffix2144
  | decide +kernel

theorem ok_root_8_3_9_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.r.l T5_9.l.r suffix2144 = some suffix2145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.r.l T5_9.l.r ([8108212144909162] ++ tail) = some tail from by
      intro tail
      rfl) suffix2145
  | decide +kernel

theorem ok_root_8_3_9_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.r.r T5_9.l.l suffix2145 = some suffix2178 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.r.r T5_9.l.l ([0, 155, 155, 155, 155, 155, 155, 155, 155, 746175852436421106, 197180703026387666, 155, 512450105919814018, 155, 8011943821437882, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 305416473046038978, 8389772186999426, 692848877064935330, 62714253470775594, 8187711088360210, 8284133506616106, 155, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix2178
  | decide +kernel

theorem ok_root_8_3_9_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.r.r T5_9.l.r suffix2178 = some suffix2179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.r.r T5_9.l.r ([8371871350213290] ++ tail) = some tail from by
      intro tail
      rfl) suffix2179
  | decide +kernel

theorem ok_root_8_3_9_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.r.l T5_9.l.l suffix2179 = some suffix2180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.r.l T5_9.l.l ([8951709832063298] ++ tail) = some tail from by
      intro tail
      rfl) suffix2180
  | decide +kernel

theorem ok_root_8_3_9_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.r.l T5_9.l.r suffix2180 = some suffix2181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.r.l T5_9.l.r ([8696700468906522] ++ tail) = some tail from by
      intro tail
      rfl) suffix2181
  | decide +kernel

theorem ok_root_8_3_9_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.r.r T5_9.l.l suffix2181 = some suffix2212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.r.r T5_9.l.l ([0, 1095, 1095, 1095, 1095, 155, 155, 155, 155, 1095, 1095, 1095, 1095, 155, 1095, 155, 155, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095] ++ tail) = some tail from by
      intro tail
      rfl) suffix2212
  | decide +kernel

theorem ok_root_8_3_9_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.r.r T5_9.l.r suffix2212 = some suffix2213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.r.r T5_9.l.r ([252198445370120314] ++ tail) = some tail from by
      intro tail
      rfl) suffix2213
  | decide +kernel

theorem ok_root_8_3_9_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.r.l T5_9.l.l suffix2213 = some suffix2245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.r.l T5_9.l.l ([0, 1095, 1095, 155, 155, 1095, 21, 155, 155, 1095, 21, 155, 1095, 21, 21, 155, 155, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 21, 1095, 1095, 21, 21, 111, 1095] ++ tail) = some tail from by
      intro tail
      rfl) suffix2245
  | decide +kernel

theorem ok_root_8_3_9_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.r.l T5_9.l.r suffix2245 = some suffix2246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.r.l T5_9.l.r ([8573486799047418] ++ tail) = some tail from by
      intro tail
      rfl) suffix2246
  | decide +kernel

theorem ok_root_8_3_9_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.r.r T5_9.l.l suffix2246 = some suffix2279 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.r.r T5_9.l.l ([0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 1095, 1095, 155, 1095, 155, 1095, 155, 155, 1095, 1095, 1095, 1095, 1095, 1095, 155, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix2279
  | decide +kernel

theorem ok_root_8_3_9_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.r.r T5_9.l.r suffix2279 = some suffix2280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.r.r T5_9.l.r ([81061492395059642] ++ tail) = some tail from by
      intro tail
      rfl) suffix2280
  | decide +kernel

theorem ok_root_8_3_9_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_3.r.l T5_9.l.l suffix2280 = some suffix2281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_3.r.l T5_9.l.l ([8512669085518234] ++ tail) = some tail from by
      intro tail
      rfl) suffix2281
  | decide +kernel

theorem ok_root_8_3_9_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_3.r.l T5_9.l.r suffix2281 = some suffix2282 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_3.r.l T5_9.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2282
  | decide +kernel

theorem ok_root_8_3_9_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_3.r.r T5_9.l.l suffix2282 = some suffix2283 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_3.r.r T5_9.l.l ([342271029889562290] ++ tail) = some tail from by
      intro tail
      rfl) suffix2283
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_00
