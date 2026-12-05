import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_04.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_0_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_6.r.v) T1_2.r T2_4.l T3_3.r T4_0.r T5_6.r suffix1588 = some suffix1619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_6.r.v) T1_2.r T2_4.l T3_3.r T4_0.r T5_6.r ([0, 21, 21, 0, 371, 383, 383, 383, 383, 383, 383, 383, 383, 21, 21, 21, 0, 383, 21, 383, 383, 383, 383, 383, 21, 383, 383, 383, 383, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1619
  | decide +kernel

theorem ok_root_3_0_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.l.v).add T4_0.l.v).add T5_6.l.v) T1_2.r T2_4.r T3_3.l T4_0.l T5_6.l suffix1619 = some suffix1620 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.l.v).add T4_0.l.v).add T5_6.l.v) T1_2.r T2_4.r T3_3.l T4_0.l T5_6.l ([7888259687869322] ++ tail) = some tail from by
      intro tail
      rfl) suffix1620
  | decide +kernel

theorem ok_root_3_0_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.l.v).add T4_0.l.v).add T5_6.r.v) T1_2.r T2_4.r T3_3.l T4_0.l T5_6.r suffix1620 = some suffix1633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.l.v).add T4_0.l.v).add T5_6.r.v) T1_2.r T2_4.r T3_3.l T4_0.l T5_6.r ([0, 207161484070013626, 21, 21, 8502964156533934, 513406190451706346, 459239627044985958, 21, 8534189785736222, 21, 8555354553592854, 54039517721659826, 8924108135246714] ++ tail) = some tail from by
      intro tail
      rfl) suffix1633
  | decide +kernel

theorem ok_root_3_0_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.l.v).add T4_0.r.v).add T5_6.l.v) T1_2.r T2_4.r T3_3.l T4_0.r T5_6.l suffix1633 = some suffix1633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.l.v).add T4_0.r.v).add T5_6.l.v) T1_2.r T2_4.r T3_3.l T4_0.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1633
  | decide +kernel

theorem ok_root_3_0_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.l.v).add T4_0.r.v).add T5_6.r.v) T1_2.r T2_4.r T3_3.l T4_0.r T5_6.r suffix1633 = some suffix1635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.l.v).add T4_0.r.v).add T5_6.r.v) T1_2.r T2_4.r T3_3.l T4_0.r T5_6.r ([0, 8414475997371870] ++ tail) = some tail from by
      intro tail
      rfl) suffix1635
  | decide +kernel

theorem ok_root_3_0_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.r.v).add T4_0.l.v).add T5_6.l.v) T1_2.r T2_4.r T3_3.r T4_0.l T5_6.l suffix1635 = some suffix1636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.r.v).add T4_0.l.v).add T5_6.l.v) T1_2.r T2_4.r T3_3.r T4_0.l T5_6.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1636
  | decide +kernel

theorem ok_root_3_0_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.r.v).add T4_0.l.v).add T5_6.r.v) T1_2.r T2_4.r T3_3.r T4_0.l T5_6.r suffix1636 = some suffix1658 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.r.v).add T4_0.l.v).add T5_6.r.v) T1_2.r T2_4.r T3_3.r T4_0.l T5_6.r ([0, 21, 21, 7941049878647834, 21, 0, 21, 21, 707, 707, 21, 707, 21, 21, 707, 707, 21, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1658
  | decide +kernel

theorem ok_root_3_0_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.r.v).add T4_0.r.v).add T5_6.l.v) T1_2.r T2_4.r T3_3.r T4_0.r T5_6.l suffix1658 = some suffix1658 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.r.v).add T4_0.r.v).add T5_6.l.v) T1_2.r T2_4.r T3_3.r T4_0.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1658
  | decide +kernel

theorem ok_root_3_0_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.r.v).add T4_0.r.v).add T5_6.r.v) T1_2.r T2_4.r T3_3.r T4_0.r T5_6.r suffix1658 = some suffix1661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.r.v).add T4_0.r.v).add T5_6.r.v) T1_2.r T2_4.r T3_3.r T4_0.r T5_6.r ([0, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1661
  | decide +kernel

theorem ok_root_3_0_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_4.v).add T3_3.v).add T4_0.v).add T5_6.v) T1_2 T2_4 T3_3 T4_0 T5_6 suffix1088 = some suffix1661 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_4 T3_3 T4_0 T5_6 suffix1089 = some suffix1661
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1094)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1094)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1092)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1091)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1090)
            · exact ok_root_3_0_6_b0
            · exact ok_root_3_0_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1091)
            · exact ok_root_3_0_6_b2
            · exact ok_root_3_0_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1093)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1092)
            · exact ok_root_3_0_6_b4
            · exact ok_root_3_0_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1093)
            · exact ok_root_3_0_6_b6
            · exact ok_root_3_0_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1094)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1094)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1094)
            · exact ok_root_3_0_6_b8
            · exact ok_root_3_0_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1094)
            · exact ok_root_3_0_6_b10
            · exact ok_root_3_0_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1094)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1094)
            · exact ok_root_3_0_6_b12
            · exact ok_root_3_0_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1094)
            · exact ok_root_3_0_6_b14
            · exact ok_root_3_0_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1619)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1480)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1443)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1095)
            · exact ok_root_3_0_6_b16
            · exact ok_root_3_0_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1443)
            · exact ok_root_3_0_6_b18
            · exact ok_root_3_0_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1588)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1481)
            · exact ok_root_3_0_6_b20
            · exact ok_root_3_0_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1588)
            · exact ok_root_3_0_6_b22
            · exact ok_root_3_0_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1635)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1633)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1620)
            · exact ok_root_3_0_6_b24
            · exact ok_root_3_0_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1633)
            · exact ok_root_3_0_6_b26
            · exact ok_root_3_0_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1658)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1636)
            · exact ok_root_3_0_6_b28
            · exact ok_root_3_0_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1658)
            · exact ok_root_3_0_6_b30
            · exact ok_root_3_0_6_b31

theorem ok_root_3_0_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.l.v).add T5_7.l.v) T1_2.l T2_4.l T3_3.l T4_0.l T5_7.l suffix1662 = some suffix1663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.l.v).add T5_7.l.v) T1_2.l T2_4.l T3_3.l T4_0.l T5_7.l ([62799712653482778] ++ tail) = some tail from by
      intro tail
      rfl) suffix1663
  | decide +kernel

theorem ok_root_3_0_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.l.v).add T5_7.r.v) T1_2.l T2_4.l T3_3.l T4_0.l T5_7.r suffix1663 = some suffix1664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.l.v).add T5_7.r.v) T1_2.l T2_4.l T3_3.l T4_0.l T5_7.r ([2327111968939587082] ++ tail) = some tail from by
      intro tail
      rfl) suffix1664
  | decide +kernel

theorem ok_root_3_0_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_7.l.v) T1_2.l T2_4.l T3_3.l T4_0.r T5_7.l suffix1664 = some suffix1665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_7.l.v) T1_2.l T2_4.l T3_3.l T4_0.r T5_7.l ([107404700762893518] ++ tail) = some tail from by
      intro tail
      rfl) suffix1665
  | decide +kernel

theorem ok_root_3_0_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_7.r.v) T1_2.l T2_4.l T3_3.l T4_0.r T5_7.r suffix1665 = some suffix1666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_7.r.v) T1_2.l T2_4.l T3_3.l T4_0.r T5_7.r ([1957623285515614354] ++ tail) = some tail from by
      intro tail
      rfl) suffix1666
  | decide +kernel

theorem ok_root_3_0_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.l.v).add T5_7.l.v) T1_2.l T2_4.l T3_3.r T4_0.l T5_7.l suffix1666 = some suffix1667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.l.v).add T5_7.l.v) T1_2.l T2_4.l T3_3.r T4_0.l T5_7.l ([8063441884420834] ++ tail) = some tail from by
      intro tail
      rfl) suffix1667
  | decide +kernel

theorem ok_root_3_0_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.l.v).add T5_7.r.v) T1_2.l T2_4.l T3_3.r T4_0.l T5_7.r suffix1667 = some suffix1668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.l.v).add T5_7.r.v) T1_2.l T2_4.l T3_3.r T4_0.l T5_7.r ([1080147636377351666] ++ tail) = some tail from by
      intro tail
      rfl) suffix1668
  | decide +kernel

theorem ok_root_3_0_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_7.l.v) T1_2.l T2_4.l T3_3.r T4_0.r T5_7.l suffix1668 = some suffix1669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_7.l.v) T1_2.l T2_4.l T3_3.r T4_0.r T5_7.l ([7882830422854482] ++ tail) = some tail from by
      intro tail
      rfl) suffix1669
  | decide +kernel

theorem ok_root_3_0_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_7.r.v) T1_2.l T2_4.l T3_3.r T4_0.r T5_7.r suffix1669 = some suffix1670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_7.r.v) T1_2.l T2_4.l T3_3.r T4_0.r T5_7.r ([575559228027041946] ++ tail) = some tail from by
      intro tail
      rfl) suffix1670
  | decide +kernel

theorem ok_root_3_0_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.l.v).add T4_0.l.v).add T5_7.l.v) T1_2.l T2_4.r T3_3.l T4_0.l T5_7.l suffix1670 = some suffix1671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.l.v).add T4_0.l.v).add T5_7.l.v) T1_2.l T2_4.r T3_3.l T4_0.l T5_7.l ([1354761060593010450] ++ tail) = some tail from by
      intro tail
      rfl) suffix1671
  | decide +kernel

theorem ok_root_3_0_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.l.v).add T4_0.l.v).add T5_7.r.v) T1_2.l T2_4.r T3_3.l T4_0.l T5_7.r suffix1671 = some suffix1671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.l.v).add T4_0.l.v).add T5_7.r.v) T1_2.l T2_4.r T3_3.l T4_0.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1671
  | decide +kernel

theorem ok_root_3_0_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.l.v).add T4_0.r.v).add T5_7.l.v) T1_2.l T2_4.r T3_3.l T4_0.r T5_7.l suffix1671 = some suffix1671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.l.v).add T4_0.r.v).add T5_7.l.v) T1_2.l T2_4.r T3_3.l T4_0.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1671
  | decide +kernel

theorem ok_root_3_0_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.l.v).add T4_0.r.v).add T5_7.r.v) T1_2.l T2_4.r T3_3.l T4_0.r T5_7.r suffix1671 = some suffix1671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.l.v).add T4_0.r.v).add T5_7.r.v) T1_2.l T2_4.r T3_3.l T4_0.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1671
  | decide +kernel

theorem ok_root_3_0_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.r.v).add T4_0.l.v).add T5_7.l.v) T1_2.l T2_4.r T3_3.r T4_0.l T5_7.l suffix1671 = some suffix1671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.r.v).add T4_0.l.v).add T5_7.l.v) T1_2.l T2_4.r T3_3.r T4_0.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1671
  | decide +kernel

theorem ok_root_3_0_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.r.v).add T4_0.l.v).add T5_7.r.v) T1_2.l T2_4.r T3_3.r T4_0.l T5_7.r suffix1671 = some suffix1671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.r.v).add T4_0.l.v).add T5_7.r.v) T1_2.l T2_4.r T3_3.r T4_0.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1671
  | decide +kernel

theorem ok_root_3_0_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.r.v).add T4_0.r.v).add T5_7.l.v) T1_2.l T2_4.r T3_3.r T4_0.r T5_7.l suffix1671 = some suffix1672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.r.v).add T4_0.r.v).add T5_7.l.v) T1_2.l T2_4.r T3_3.r T4_0.r T5_7.l ([8115124676987338] ++ tail) = some tail from by
      intro tail
      rfl) suffix1672
  | decide +kernel

theorem ok_root_3_0_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.r.v).add T4_0.r.v).add T5_7.r.v) T1_2.l T2_4.r T3_3.r T4_0.r T5_7.r suffix1672 = some suffix1673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.r.v).add T4_0.r.v).add T5_7.r.v) T1_2.l T2_4.r T3_3.r T4_0.r T5_7.r ([1867727215457965370] ++ tail) = some tail from by
      intro tail
      rfl) suffix1673
  | decide +kernel

theorem ok_root_3_0_7_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.l.l T5_7.l.l suffix1674 = some suffix1707 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.l.l T5_7.l.l ([0, 72054138429221538, 729579254721861602, 371, 371, 8749219136228090, 306241421737973986, 371, 371, 432341679541504410, 1098873969361004250, 306240804310338234, 990734750424139794, 45032592112462434, 675536119247542226, 8924587541195594, 531420836900227314, 1295, 1279, 54039585694698402, 371, 1295, 594471780617795402, 371, 371, 707, 1607604754013226298, 531420639867955754, 1526408019584829106, 707, 1026816778563794474, 72054061329320674, 873694245514315658] ++ tail) = some tail from by
      intro tail
      rfl) suffix1707
  | decide +kernel

theorem ok_root_3_0_7_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.l.l T5_7.l.r suffix1707 = some suffix1738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.l.l T5_7.l.r ([0, 1279, 1279, 371, 1279, 1017809750738965946, 1279, 371, 371, 13, 1279, 1279, 1400615204239668394, 1247492705449358818, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 371, 371, 2507884875004146286, 1279, 1279, 1279, 2021988695962997278, 2877092263622193158, 1279, 1279] ++ tail) = some tail from by
      intro tail
      rfl) suffix1738
  | decide +kernel

theorem ok_root_3_0_7_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.l.r T5_7.l.l suffix1738 = some suffix1771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.l.r T5_7.l.l ([0, 371, 371, 371, 371, 371, 371, 371, 371, 189147136932195290, 13, 90067885251775742, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 387305340483144626, 1279, 243190058282339662, 371, 371, 371, 371, 371] ++ tail) = some tail from by
      intro tail
      rfl) suffix1771
  | decide +kernel

theorem ok_root_3_0_7_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.l.r T5_7.l.r suffix1771 = some suffix1802 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.l.r T5_7.l.r ([0, 371, 371, 371, 371, 371, 371, 371, 371, 1279, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 1279, 1279, 371, 1279, 371, 371, 371, 371] ++ tail) = some tail from by
      intro tail
      rfl) suffix1802
  | decide +kernel

theorem ok_root_3_0_7_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_0.l.l T5_7.l.l suffix1802 = some suffix1835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_0.l.l T5_7.l.l ([0, 8538516316121898, 371, 371, 371, 21, 5, 371, 371, 8749219111144130, 297234222474885314, 8661224039025506, 371, 21, 8969095285725578, 21, 371, 1295, 144112405599418490, 371, 371, 8415817204062986, 8811400528607570, 371, 371, 8854797863131714, 567450200033441618, 8731609904392994, 371, 8617749688433306, 180141134007916634, 8520924209670978, 371] ++ tail) = some tail from by
      intro tail
      rfl) suffix1835
  | decide +kernel

theorem ok_root_3_0_7_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_0.l.l T5_7.l.r suffix1835 = some suffix1836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_0.l.l T5_7.l.r ([1175172112285955258] ++ tail) = some tail from by
      intro tail
      rfl) suffix1836
  | decide +kernel

theorem ok_root_3_0_7_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_0.l.r T5_7.l.l suffix1836 = some suffix1869 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_0.l.r T5_7.l.l ([0, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371] ++ tail) = some tail from by
      intro tail
      rfl) suffix1869
  | decide +kernel

theorem ok_root_3_0_7_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_0.l.r T5_7.l.r suffix1869 = some suffix1902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_0.l.r T5_7.l.r ([0, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371] ++ tail) = some tail from by
      intro tail
      rfl) suffix1902
  | decide +kernel

theorem ok_root_3_0_7_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.r T3_3.l.l T4_0.l.l T5_7.l.l suffix1902 = some suffix1903 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.r T3_3.l.l T4_0.l.l T5_7.l.l ([1166216806326314834] ++ tail) = some tail from by
      intro tail
      rfl) suffix1903
  | decide +kernel

theorem ok_root_3_0_7_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.r T3_3.l.l T4_0.l.l T5_7.l.r suffix1903 = some suffix1904 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.r T3_3.l.l T4_0.l.l T5_7.l.r ([2579660994241323838] ++ tail) = some tail from by
      intro tail
      rfl) suffix1904
  | decide +kernel

theorem ok_root_3_0_7_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.r T3_3.l.l T4_0.l.r T5_7.l.l suffix1904 = some suffix1905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.r T3_3.l.l T4_0.l.r T5_7.l.l ([1080446103584958810] ++ tail) = some tail from by
      intro tail
      rfl) suffix1905
  | decide +kernel

theorem ok_root_3_0_7_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.r T3_3.l.l T4_0.l.r T5_7.l.r suffix1905 = some suffix1906 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.r T3_3.l.l T4_0.l.r T5_7.l.r ([2399385067910169914] ++ tail) = some tail from by
      intro tail
      rfl) suffix1906
  | decide +kernel

theorem ok_root_3_0_7_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.r T3_3.l.r T4_0.l.l T5_7.l.l suffix1906 = some suffix1907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.r T3_3.l.r T4_0.l.l T5_7.l.l ([216169163422546098] ++ tail) = some tail from by
      intro tail
      rfl) suffix1907
  | decide +kernel

theorem ok_root_3_0_7_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.r T3_3.l.r T4_0.l.l T5_7.l.r suffix1907 = some suffix1908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.r T3_3.l.r T4_0.l.l T5_7.l.r ([1904736776178242174] ++ tail) = some tail from by
      intro tail
      rfl) suffix1908
  | decide +kernel

theorem ok_root_3_0_7_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.r T3_3.l.r T4_0.l.r T5_7.l.l suffix1908 = some suffix1909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.r T3_3.l.r T4_0.l.r T5_7.l.l ([8959368647813778] ++ tail) = some tail from by
      intro tail
      rfl) suffix1909
  | decide +kernel

theorem ok_root_3_0_7_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.r T3_3.l.r T4_0.l.r T5_7.l.r suffix1909 = some suffix1910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.r T3_3.l.r T4_0.l.r T5_7.l.r ([1733327311755916546] ++ tail) = some tail from by
      intro tail
      rfl) suffix1910
  | decide +kernel

theorem ok_root_3_0_7_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.l T3_3.l.l T4_0.l.l T5_7.l.l suffix1910 = some suffix1943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.l T3_3.l.l T4_0.l.l T5_7.l.l ([0, 619, 619, 619, 619, 619, 619, 619, 371, 707, 707, 707, 2282572952646403306, 707, 707, 707, 707, 619, 619, 619, 619, 619, 619, 383, 619, 707, 707, 707, 707, 707, 707, 707, 707] ++ tail) = some tail from by
      intro tail
      rfl) suffix1943
  | decide +kernel

theorem ok_root_3_0_7_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.l T3_3.l.l T4_0.l.l T5_7.l.r suffix1943 = some suffix1976 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.l T3_3.l.l T4_0.l.l T5_7.l.r ([0, 619, 1279, 619, 619, 619, 1279, 371, 619, 3282116983037054982, 1279, 1279, 1279, 2877030802556325894, 3344759114922504198, 1279, 1279, 619, 619, 619, 619, 619, 619, 619, 619, 3799209175493279750, 3871055955238969350, 1279, 1279, 1295, 3708970576416673798, 1279, 1279] ++ tail) = some tail from by
      intro tail
      rfl) suffix1976
  | decide +kernel

theorem ok_root_3_0_7_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.l T3_3.l.l T4_0.l.r T5_7.l.l suffix1976 = some suffix2009 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.l T3_3.l.l T4_0.l.r T5_7.l.l ([0, 619, 371, 371, 371, 371, 371, 371, 371, 891426861137259370, 1279, 819219734003678582, 1279, 707, 371, 371, 371, 619, 619, 619, 619, 383, 371, 371, 371, 707, 1567, 2137389847785061338, 1279, 383, 707, 383, 371] ++ tail) = some tail from by
      intro tail
      rfl) suffix2009
  | decide +kernel

theorem ok_root_3_0_7_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.l T3_3.l.l T4_0.l.r T5_7.l.r suffix2009 = some suffix2042 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.l T3_3.l.l T4_0.l.r T5_7.l.r ([0, 371, 619, 371, 371, 371, 371, 371, 371, 1279, 1279, 1279, 1279, 371, 371, 371, 371, 619, 619, 619, 619, 371, 371, 371, 371, 1279, 1279, 1279, 1279, 619, 1279, 371, 371] ++ tail) = some tail from by
      intro tail
      rfl) suffix2042
  | decide +kernel

theorem ok_root_3_0_7_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.l T3_3.l.r T4_0.l.l T5_7.l.l suffix2042 = some suffix2075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.l T3_3.l.r T4_0.l.l T5_7.l.l ([0, 1295, 1295, 371, 371, 1295, 1295, 371, 371, 707, 707, 707, 1295, 707, 1295, 383, 216169939591755754, 707, 619, 383, 383, 1295, 1295, 383, 383, 707, 707, 383, 707, 707, 707, 383, 383] ++ tail) = some tail from by
      intro tail
      rfl) suffix2075
  | decide +kernel

theorem ok_root_3_0_7_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.l T3_3.l.r T4_0.l.l T5_7.l.r suffix2075 = some suffix2108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.l T3_3.l.r T4_0.l.l T5_7.l.r ([0, 2048220246065541782, 2948522220130856966, 371, 371, 1588827219235435618, 5, 371, 371, 2318787247765188830, 3065703295251763206, 2219953865858478302, 1279, 1796291182649668326, 5, 371, 2705683665601425446, 619, 3519688162730881030, 619, 619, 1295, 5, 371, 3362036113366495238, 1295, 3510909189934624774, 1295, 1279, 1295, 3272359421538881542, 1295, 3389320967585591302] ++ tail) = some tail from by
      intro tail
      rfl) suffix2108
  | decide +kernel

theorem ok_root_3_0_7_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.l T3_3.l.r T4_0.l.r T5_7.l.l suffix2108 = some suffix2141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.l T3_3.l.r T4_0.l.r T5_7.l.l ([0, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 383, 371, 371, 371, 383, 371, 371, 371] ++ tail) = some tail from by
      intro tail
      rfl) suffix2141
  | decide +kernel

theorem ok_root_3_0_7_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.l T3_3.l.r T4_0.l.r T5_7.l.r suffix2141 = some suffix2174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.l T3_3.l.r T4_0.l.r T5_7.l.r ([0, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371] ++ tail) = some tail from by
      intro tail
      rfl) suffix2174
  | decide +kernel

theorem ok_root_3_0_7_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.r T3_3.l.l T4_0.l.l T5_7.l.l suffix2174 = some suffix2207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.r T3_3.l.l T4_0.l.l T5_7.l.l ([0, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707] ++ tail) = some tail from by
      intro tail
      rfl) suffix2207
  | decide +kernel

theorem ok_root_3_0_7_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.r T3_3.l.l T4_0.l.l T5_7.l.r suffix2207 = some suffix2208 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.r T3_3.l.l T4_0.l.l T5_7.l.r ([3547411658608435206] ++ tail) = some tail from by
      intro tail
      rfl) suffix2208
  | decide +kernel

theorem ok_root_3_0_7_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.r T3_3.l.l T4_0.l.r T5_7.l.l suffix2208 = some suffix2241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.r T3_3.l.l T4_0.l.r T5_7.l.l ([0, 707, 2390404257332291122, 1444964995309746906, 2336273101116458866, 707, 707, 603302038143659062, 1895210608511166410, 707, 707, 9, 9, 707, 707, 707, 2147271450147243818, 707, 707, 707, 3155290602947618394, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707] ++ tail) = some tail from by
      intro tail
      rfl) suffix2241
  | decide +kernel

theorem ok_root_3_0_7_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.r T3_3.l.l T4_0.l.r T5_7.l.r suffix2241 = some suffix2274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.r T3_3.l.l T4_0.l.r T5_7.l.r ([0, 1279, 1279, 1279, 1279, 2840693851107713846, 1279, 1279, 1279, 13, 13, 13, 13, 2858642278978126758, 3380857525638988174, 2822525521196410010, 13, 3853286886279905726, 1279, 1279, 1279, 707, 1279, 1279, 1279, 707, 3961426053719089318, 3547112480412885934, 13, 707, 3961426156664283142, 707, 4015372492333260974] ++ tail) = some tail from by
      intro tail
      rfl) suffix2274
  | decide +kernel

theorem ok_root_3_0_7_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.r T3_3.l.r T4_0.l.l T5_7.l.l suffix2274 = some suffix2307 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.r T3_3.l.r T4_0.l.l T5_7.l.l ([0, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707] ++ tail) = some tail from by
      intro tail
      rfl) suffix2307
  | decide +kernel

theorem ok_root_3_0_7_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.r T3_3.l.r T4_0.l.l T5_7.l.r suffix2307 = some suffix2339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.r T3_3.l.r T4_0.l.l T5_7.l.r ([0, 2571164070816075782, 3155854075115237382, 2516988831148233046, 3227929012482682886, 2039775099766174070, 5, 1895905773091811734, 2903876753187057670, 707, 3236984513015074822, 707, 3309068229304053766, 2283188678215790678, 2237932779909689822, 3048009164534509574, 707, 3502077530648801286, 707, 3637088616660930566, 707, 3308537323120414726, 707, 3416526811351568390, 707, 3511233928754196486, 707, 707, 707, 1, 707, 3452695963975733254] ++ tail) = some tail from by
      intro tail
      rfl) suffix2339
  | decide +kernel

theorem ok_root_3_0_7_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.r T3_3.l.r T4_0.l.r T5_7.l.l suffix2339 = some suffix2372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.r T3_3.l.r T4_0.l.r T5_7.l.l ([0, 707, 707, 383, 371, 383, 540428250710603786, 383, 371, 707, 707, 707, 1688220947294775178, 707, 707, 8933135179820026, 954644381072517186, 383, 707, 383, 383, 383, 383, 383, 371, 707, 707, 707, 707, 707, 707, 383, 383] ++ tail) = some tail from by
      intro tail
      rfl) suffix2372
  | decide +kernel

theorem ok_root_3_0_7_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.r T3_3.l.r T4_0.l.r T5_7.l.r suffix2372 = some suffix2405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.r T3_3.l.r T4_0.l.r T5_7.l.r ([0, 2462743325790175974, 1279, 371, 371, 371, 371, 371, 371, 2615672199275324262, 3272920668012732670, 2588527456413959282, 3236786318036607486, 2219716071545475902, 3075004176719417454, 2201525751460349042, 3047833045579014542, 707, 1279, 371, 371, 707, 3565022295132139526, 371, 371, 707, 3799305606405103622, 707, 3988377368596684806, 707, 3592219411398815750, 707, 3781264819650117638] ++ tail) = some tail from by
      intro tail
      rfl) suffix2405
  | decide +kernel

theorem ok_root_3_0_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.l.v).add T4_0.l.v).add T5_7.l.v) T1_2.r T2_4.l T3_3.l T4_0.l T5_7.l suffix1673 = some suffix2405 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_4.l T3_3.l T4_0.l T5_7.l suffix1674 = some suffix2405
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1910)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1902)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1802)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1738)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1707)
            · exact ok_root_3_0_7_b16_b0
            · exact ok_root_3_0_7_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1771)
            · exact ok_root_3_0_7_b16_b2
            · exact ok_root_3_0_7_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1836)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1835)
            · exact ok_root_3_0_7_b16_b4
            · exact ok_root_3_0_7_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1869)
            · exact ok_root_3_0_7_b16_b6
            · exact ok_root_3_0_7_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1906)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1904)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1903)
            · exact ok_root_3_0_7_b16_b8
            · exact ok_root_3_0_7_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1905)
            · exact ok_root_3_0_7_b16_b10
            · exact ok_root_3_0_7_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1908)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1907)
            · exact ok_root_3_0_7_b16_b12
            · exact ok_root_3_0_7_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1909)
            · exact ok_root_3_0_7_b16_b14
            · exact ok_root_3_0_7_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2174)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2042)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1976)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1943)
            · exact ok_root_3_0_7_b16_b16
            · exact ok_root_3_0_7_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2009)
            · exact ok_root_3_0_7_b16_b18
            · exact ok_root_3_0_7_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2108)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2075)
            · exact ok_root_3_0_7_b16_b20
            · exact ok_root_3_0_7_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2141)
            · exact ok_root_3_0_7_b16_b22
            · exact ok_root_3_0_7_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2274)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2208)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2207)
            · exact ok_root_3_0_7_b16_b24
            · exact ok_root_3_0_7_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2241)
            · exact ok_root_3_0_7_b16_b26
            · exact ok_root_3_0_7_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2339)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2307)
            · exact ok_root_3_0_7_b16_b28
            · exact ok_root_3_0_7_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2372)
            · exact ok_root_3_0_7_b16_b30
            · exact ok_root_3_0_7_b16_b31

theorem ok_root_3_0_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.l.v).add T4_0.l.v).add T5_7.r.v) T1_2.r T2_4.l T3_3.l T4_0.l T5_7.r suffix2405 = some suffix2493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.l.v).add T4_0.l.v).add T5_7.r.v) T1_2.r T2_4.l T3_3.l T4_0.l T5_7.r ([0, 3362957681780822022, 3128708722565804550, 13, 2858779329930686470, 2642694010824552710, 5, 13, 13, 3137874586351587334, 3020811447592882430, 3852909765473628166, 3888859560830525446, 0, 1279, 1279, 1279, 1279, 371, 1279, 371, 1279, 1279, 1279, 1279, 1279, 1279, 371, 1279, 619, 1279, 1279, 1279, 619, 1279, 371, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 4041832212925980678, 3564741408087961606, 5, 0, 371, 1279, 371, 371, 371, 371, 371, 371, 1279, 371, 371, 371, 1279, 371, 371, 371, 1279, 371, 371, 371, 1279, 371, 371, 1279, 1279, 371, 1279, 371, 1279, 371, 371, 3834649428328853510, 3754155595673788422, 3790052700288049158, 3952234428258639878, 13, 3537974412260200454, 3690973362549415942, 3762899298508800006] ++ tail) = some tail from by
      intro tail
      rfl) suffix2493
  | decide +kernel

theorem ok_root_3_0_7_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.r.l T5_7.l.l suffix2494 = some suffix2511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.r.l T5_7.l.l ([0, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 108082009691782902, 371, 371, 371, 371] ++ tail) = some tail from by
      intro tail
      rfl) suffix2511
  | decide +kernel

theorem ok_root_3_0_7_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.r.l T5_7.l.r suffix2511 = some suffix2530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.r.l T5_7.l.r ([0, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371] ++ tail) = some tail from by
      intro tail
      rfl) suffix2530
  | decide +kernel

theorem ok_root_3_0_7_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.r.r T5_7.l.l suffix2530 = some suffix2531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.r.r T5_7.l.l ([26445933815160830] ++ tail) = some tail from by
      intro tail
      rfl) suffix2531
  | decide +kernel

theorem ok_root_3_0_7_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.r.r T5_7.l.r suffix2531 = some suffix2532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.r.r T5_7.l.r ([1390578751583824706] ++ tail) = some tail from by
      intro tail
      rfl) suffix2532
  | decide +kernel

theorem ok_root_3_0_7_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_0.r.l T5_7.l.l suffix2532 = some suffix2555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_0.r.l T5_7.l.l ([0, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371] ++ tail) = some tail from by
      intro tail
      rfl) suffix2555
  | decide +kernel

theorem ok_root_3_0_7_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_0.r.l T5_7.l.r suffix2555 = some suffix2583 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_0.r.l T5_7.l.r ([0, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371] ++ tail) = some tail from by
      intro tail
      rfl) suffix2583
  | decide +kernel

theorem ok_root_3_0_7_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_0.r.r T5_7.l.l suffix2583 = some suffix2584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_0.r.r T5_7.l.l ([8098249195597318] ++ tail) = some tail from by
      intro tail
      rfl) suffix2584
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_04
