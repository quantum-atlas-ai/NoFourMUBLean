import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell05_06.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_0_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.r.v).add T5_3.l.v) T1_5.l T2_6.l T3_1.l T4_0.r T5_3.l suffix1150 = some suffix1665 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_6.l T3_1.l T4_0.r T5_3.l suffix1151 = some suffix1665
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1420)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1284)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1155)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1153)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1152)
            · exact ok_root_1_0_3_b2_b0
            · exact ok_root_1_0_3_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1154)
            · exact ok_root_1_0_3_b2_b2
            · exact ok_root_1_0_3_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1221)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1188)
            · exact ok_root_1_0_3_b2_b4
            · exact ok_root_1_0_3_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1251)
            · exact ok_root_1_0_3_b2_b6
            · exact ok_root_1_0_3_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1288)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1286)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1285)
            · exact ok_root_1_0_3_b2_b8
            · exact ok_root_1_0_3_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1287)
            · exact ok_root_1_0_3_b2_b10
            · exact ok_root_1_0_3_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1354)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1321)
            · exact ok_root_1_0_3_b2_b12
            · exact ok_root_1_0_3_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1387)
            · exact ok_root_1_0_3_b2_b14
            · exact ok_root_1_0_3_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1530)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1424)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1422)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1421)
            · exact ok_root_1_0_3_b2_b16
            · exact ok_root_1_0_3_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1423)
            · exact ok_root_1_0_3_b2_b18
            · exact ok_root_1_0_3_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1485)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1452)
            · exact ok_root_1_0_3_b2_b20
            · exact ok_root_1_0_3_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1501)
            · exact ok_root_1_0_3_b2_b22
            · exact ok_root_1_0_3_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1534)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1532)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1531)
            · exact ok_root_1_0_3_b2_b24
            · exact ok_root_1_0_3_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1533)
            · exact ok_root_1_0_3_b2_b26
            · exact ok_root_1_0_3_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1600)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1567)
            · exact ok_root_1_0_3_b2_b28
            · exact ok_root_1_0_3_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1632)
            · exact ok_root_1_0_3_b2_b30
            · exact ok_root_1_0_3_b2_b31

theorem ok_root_1_0_3_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.l T3_1.l.l T4_0.r.l T5_3.r.l suffix1666 = some suffix1667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.l T3_1.l.l T4_0.r.l T5_3.r.l ([305281609366436090] ++ tail) = some tail from by
      intro tail
      rfl) suffix1667
  | decide +kernel

theorem ok_root_1_0_3_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.l T3_1.l.l T4_0.r.l T5_3.r.r suffix1667 = some suffix1668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.l T3_1.l.l T4_0.r.l T5_3.r.r ([8263979444975642] ++ tail) = some tail from by
      intro tail
      rfl) suffix1668
  | decide +kernel

theorem ok_root_1_0_3_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.l T3_1.l.l T4_0.r.r T5_3.r.l suffix1668 = some suffix1669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.l T3_1.l.l T4_0.r.r T5_3.r.l ([727991053914241674] ++ tail) = some tail from by
      intro tail
      rfl) suffix1669
  | decide +kernel

theorem ok_root_1_0_3_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.l T3_1.l.l T4_0.r.r T5_3.r.r suffix1669 = some suffix1669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.l T3_1.l.l T4_0.r.r T5_3.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1669
  | decide +kernel

theorem ok_root_1_0_3_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.l T3_1.l.r T4_0.r.l T5_3.r.l suffix1669 = some suffix1702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.l T3_1.l.r T4_0.r.l T5_3.r.l ([0, 739, 739, 739, 847, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 847, 847, 847, 847, 739, 847, 739, 847, 847, 847, 847, 847, 739, 739, 739, 739] ++ tail) = some tail from by
      intro tail
      rfl) suffix1702
  | decide +kernel

theorem ok_root_1_0_3_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.l T3_1.l.r T4_0.r.l T5_3.r.r suffix1702 = some suffix1722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.l T3_1.l.r T4_0.r.l T5_3.r.r ([0, 847, 847, 847, 847, 847, 847, 739, 739, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847] ++ tail) = some tail from by
      intro tail
      rfl) suffix1722
  | decide +kernel

theorem ok_root_1_0_3_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.l T3_1.l.r T4_0.r.r T5_3.r.l suffix1722 = some suffix1754 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.l T3_1.l.r T4_0.r.r T5_3.r.l ([0, 847, 847, 847, 739, 739, 847, 847, 739, 847, 847, 847, 739, 739, 739, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 739, 847, 847, 847] ++ tail) = some tail from by
      intro tail
      rfl) suffix1754
  | decide +kernel

theorem ok_root_1_0_3_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.l T3_1.l.r T4_0.r.r T5_3.r.r suffix1754 = some suffix1764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.l T3_1.l.r T4_0.r.r T5_3.r.r ([0, 847, 847, 847, 847, 847, 847, 847, 847, 847] ++ tail) = some tail from by
      intro tail
      rfl) suffix1764
  | decide +kernel

theorem ok_root_1_0_3_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.r T3_1.l.l T4_0.r.l T5_3.r.l suffix1764 = some suffix1765 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.r T3_1.l.l T4_0.r.l T5_3.r.l ([205978667115870018] ++ tail) = some tail from by
      intro tail
      rfl) suffix1765
  | decide +kernel

theorem ok_root_1_0_3_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.r T3_1.l.l T4_0.r.l T5_3.r.r suffix1765 = some suffix1765 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.r T3_1.l.l T4_0.r.l T5_3.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1765
  | decide +kernel

theorem ok_root_1_0_3_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.r T3_1.l.l T4_0.r.r T5_3.r.l suffix1765 = some suffix1766 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.r T3_1.l.l T4_0.r.r T5_3.r.l ([151380768399030730] ++ tail) = some tail from by
      intro tail
      rfl) suffix1766
  | decide +kernel

theorem ok_root_1_0_3_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.r T3_1.l.l T4_0.r.r T5_3.r.r suffix1766 = some suffix1766 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.r T3_1.l.l T4_0.r.r T5_3.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1766
  | decide +kernel

theorem ok_root_1_0_3_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.r T3_1.l.r T4_0.r.l T5_3.r.l suffix1766 = some suffix1799 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.r T3_1.l.r T4_0.r.l T5_3.r.l ([0, 739, 739, 739, 739, 739, 739, 739, 739, 739, 847, 739, 847, 739, 739, 739, 739, 847, 847, 847, 847, 739, 739, 739, 739, 847, 847, 847, 847, 739, 847, 739, 739] ++ tail) = some tail from by
      intro tail
      rfl) suffix1799
  | decide +kernel

theorem ok_root_1_0_3_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.r T3_1.l.r T4_0.r.l T5_3.r.r suffix1799 = some suffix1812 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.r T3_1.l.r T4_0.r.l T5_3.r.r ([0, 847, 739, 739, 847, 739, 847, 847, 847, 847, 847, 847, 847] ++ tail) = some tail from by
      intro tail
      rfl) suffix1812
  | decide +kernel

theorem ok_root_1_0_3_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.r T3_1.l.r T4_0.r.r T5_3.r.l suffix1812 = some suffix1843 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.r T3_1.l.r T4_0.r.r T5_3.r.l ([0, 739, 847, 847, 739, 739, 739, 739, 847, 847, 847, 739, 739, 739, 847, 847, 847, 847, 847, 739, 739, 847, 847, 847, 847, 847, 847, 739, 847, 847, 847] ++ tail) = some tail from by
      intro tail
      rfl) suffix1843
  | decide +kernel

theorem ok_root_1_0_3_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.r T3_1.l.r T4_0.r.r T5_3.r.r suffix1843 = some suffix1852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.r T3_1.l.r T4_0.r.r T5_3.r.r ([0, 739, 847, 847, 847, 847, 847, 847, 847] ++ tail) = some tail from by
      intro tail
      rfl) suffix1852
  | decide +kernel

theorem ok_root_1_0_3_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.l T3_1.l.l T4_0.r.l T5_3.r.l suffix1852 = some suffix1853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.l T3_1.l.l T4_0.r.l T5_3.r.l ([819228528166770362] ++ tail) = some tail from by
      intro tail
      rfl) suffix1853
  | decide +kernel

theorem ok_root_1_0_3_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.l T3_1.l.l T4_0.r.l T5_3.r.r suffix1853 = some suffix1853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.l T3_1.l.l T4_0.r.l T5_3.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1853
  | decide +kernel

theorem ok_root_1_0_3_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.l T3_1.l.l T4_0.r.r T5_3.r.l suffix1853 = some suffix1854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.l T3_1.l.l T4_0.r.r T5_3.r.l ([1142819198544132274] ++ tail) = some tail from by
      intro tail
      rfl) suffix1854
  | decide +kernel

theorem ok_root_1_0_3_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.l T3_1.l.l T4_0.r.r T5_3.r.r suffix1854 = some suffix1854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.l T3_1.l.l T4_0.r.r T5_3.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1854
  | decide +kernel

theorem ok_root_1_0_3_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.l T3_1.l.r T4_0.r.l T5_3.r.l suffix1854 = some suffix1885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.l T3_1.l.r T4_0.r.l T5_3.r.l ([0, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847] ++ tail) = some tail from by
      intro tail
      rfl) suffix1885
  | decide +kernel

theorem ok_root_1_0_3_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.l T3_1.l.r T4_0.r.l T5_3.r.r suffix1885 = some suffix1896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.l T3_1.l.r T4_0.r.l T5_3.r.r ([0, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847] ++ tail) = some tail from by
      intro tail
      rfl) suffix1896
  | decide +kernel

theorem ok_root_1_0_3_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.l T3_1.l.r T4_0.r.r T5_3.r.l suffix1896 = some suffix1928 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.l T3_1.l.r T4_0.r.r T5_3.r.l ([0, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847] ++ tail) = some tail from by
      intro tail
      rfl) suffix1928
  | decide +kernel

theorem ok_root_1_0_3_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.l T3_1.l.r T4_0.r.r T5_3.r.r suffix1928 = some suffix1939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.l T3_1.l.r T4_0.r.r T5_3.r.r ([0, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847] ++ tail) = some tail from by
      intro tail
      rfl) suffix1939
  | decide +kernel

theorem ok_root_1_0_3_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.r T3_1.l.l T4_0.r.l T5_3.r.l suffix1939 = some suffix1940 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.r T3_1.l.l T4_0.r.l T5_3.r.l ([783033189646988426] ++ tail) = some tail from by
      intro tail
      rfl) suffix1940
  | decide +kernel

theorem ok_root_1_0_3_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.r T3_1.l.l T4_0.r.l T5_3.r.r suffix1940 = some suffix1940 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.r T3_1.l.l T4_0.r.l T5_3.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1940
  | decide +kernel

theorem ok_root_1_0_3_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.r T3_1.l.l T4_0.r.r T5_3.r.l suffix1940 = some suffix1941 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.r T3_1.l.l T4_0.r.r T5_3.r.l ([728567197907015426] ++ tail) = some tail from by
      intro tail
      rfl) suffix1941
  | decide +kernel

theorem ok_root_1_0_3_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.r T3_1.l.l T4_0.r.r T5_3.r.r suffix1941 = some suffix1941 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.r T3_1.l.l T4_0.r.r T5_3.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1941
  | decide +kernel

theorem ok_root_1_0_3_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.r T3_1.l.r T4_0.r.l T5_3.r.l suffix1941 = some suffix1972 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.r T3_1.l.r T4_0.r.l T5_3.r.l ([0, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847] ++ tail) = some tail from by
      intro tail
      rfl) suffix1972
  | decide +kernel

theorem ok_root_1_0_3_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.r T3_1.l.r T4_0.r.l T5_3.r.r suffix1972 = some suffix1982 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.r T3_1.l.r T4_0.r.l T5_3.r.r ([0, 847, 847, 847, 847, 847, 847, 847, 847, 847] ++ tail) = some tail from by
      intro tail
      rfl) suffix1982
  | decide +kernel

theorem ok_root_1_0_3_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.r T3_1.l.r T4_0.r.r T5_3.r.l suffix1982 = some suffix2015 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.r T3_1.l.r T4_0.r.r T5_3.r.l ([0, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 423, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847] ++ tail) = some tail from by
      intro tail
      rfl) suffix2015
  | decide +kernel

theorem ok_root_1_0_3_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.r T3_1.l.r T4_0.r.r T5_3.r.r suffix2015 = some suffix2030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.r T3_1.l.r T4_0.r.r T5_3.r.r ([0, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847] ++ tail) = some tail from by
      intro tail
      rfl) suffix2030
  | decide +kernel

theorem ok_root_1_0_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.r.v).add T5_3.r.v) T1_5.l T2_6.l T3_1.l T4_0.r T5_3.r suffix1665 = some suffix2030 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_6.l T3_1.l T4_0.r T5_3.r suffix1666 = some suffix2030
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1852)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1764)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1669)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1668)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1667)
            · exact ok_root_1_0_3_b3_b0
            · exact ok_root_1_0_3_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1669)
            · exact ok_root_1_0_3_b3_b2
            · exact ok_root_1_0_3_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1722)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1702)
            · exact ok_root_1_0_3_b3_b4
            · exact ok_root_1_0_3_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1754)
            · exact ok_root_1_0_3_b3_b6
            · exact ok_root_1_0_3_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1766)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1765)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1765)
            · exact ok_root_1_0_3_b3_b8
            · exact ok_root_1_0_3_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1766)
            · exact ok_root_1_0_3_b3_b10
            · exact ok_root_1_0_3_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1812)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1799)
            · exact ok_root_1_0_3_b3_b12
            · exact ok_root_1_0_3_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1843)
            · exact ok_root_1_0_3_b3_b14
            · exact ok_root_1_0_3_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1939)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1854)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1853)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1853)
            · exact ok_root_1_0_3_b3_b16
            · exact ok_root_1_0_3_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1854)
            · exact ok_root_1_0_3_b3_b18
            · exact ok_root_1_0_3_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1896)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
            · exact ok_root_1_0_3_b3_b20
            · exact ok_root_1_0_3_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1928)
            · exact ok_root_1_0_3_b3_b22
            · exact ok_root_1_0_3_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1941)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1940)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1940)
            · exact ok_root_1_0_3_b3_b24
            · exact ok_root_1_0_3_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1941)
            · exact ok_root_1_0_3_b3_b26
            · exact ok_root_1_0_3_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1982)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1972)
            · exact ok_root_1_0_3_b3_b28
            · exact ok_root_1_0_3_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2015)
            · exact ok_root_1_0_3_b3_b30
            · exact ok_root_1_0_3_b3_b31

theorem ok_root_1_0_3_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.l T3_1.r.l T4_0.l.l T5_3.l.l suffix2031 = some suffix2032 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.l T3_1.r.l T4_0.l.l T5_3.l.l ([2823324257002906682] ++ tail) = some tail from by
      intro tail
      rfl) suffix2032
  | decide +kernel

theorem ok_root_1_0_3_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.l T3_1.r.l T4_0.l.l T5_3.l.r suffix2032 = some suffix2033 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.l T3_1.r.l T4_0.l.l T5_3.l.r ([2823755609183371782] ++ tail) = some tail from by
      intro tail
      rfl) suffix2033
  | decide +kernel

theorem ok_root_1_0_3_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.l T3_1.r.l T4_0.l.r T5_3.l.l suffix2033 = some suffix2066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.l T3_1.r.l T4_0.l.r T5_3.l.l ([0, 423, 739, 423, 423, 1323, 739, 423, 423, 423, 739, 423, 423, 1323, 739, 423, 423, 423, 2715668556810994366, 423, 423, 9, 3602412430935351942, 423, 423, 423, 2733683092793016814, 423, 423, 3602368502009922094, 3665489360026501542, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix2066
  | decide +kernel

theorem ok_root_1_0_3_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.l T3_1.r.l T4_0.l.r T5_3.l.r suffix2066 = some suffix2099 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.l T3_1.r.l T4_0.l.r T5_3.l.r ([0, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 423, 739, 739, 739, 739, 739, 847, 847, 739, 739, 3692554912485917166, 3809727822253424950, 739, 739, 847, 739, 423, 739, 3746633429825429750, 3854807936431243318, 739, 739] ++ tail) = some tail from by
      intro tail
      rfl) suffix2099
  | decide +kernel

theorem ok_root_1_0_3_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.l T3_1.r.r T4_0.l.l T5_3.l.l suffix2099 = some suffix2100 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.l T3_1.r.r T4_0.l.l T5_3.l.l ([3817969812954637434] ++ tail) = some tail from by
      intro tail
      rfl) suffix2100
  | decide +kernel

theorem ok_root_1_0_3_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.l T3_1.r.r T4_0.l.l T5_3.l.r suffix2100 = some suffix2101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.l T3_1.r.r T4_0.l.l T5_3.l.r ([4223496630722810502] ++ tail) = some tail from by
      intro tail
      rfl) suffix2101
  | decide +kernel

theorem ok_root_1_0_3_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.l T3_1.r.r T4_0.l.r T5_3.l.l suffix2101 = some suffix2126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.l T3_1.r.r T4_0.l.r T5_3.l.l ([0, 1323, 4610511718588928742, 1323, 1323, 9, 1323, 4357289578944533898, 1323, 1323, 423, 739, 4582856819927511998, 1323, 1323, 9, 1323, 4610476482727531302, 9, 1323, 4376575037588394446, 423, 1323, 1323, 4564824829240341478] ++ tail) = some tail from by
      intro tail
      rfl) suffix2126
  | decide +kernel

theorem ok_root_1_0_3_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.l T3_1.r.r T4_0.l.r T5_3.l.r suffix2126 = some suffix2159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.l T3_1.r.r T4_0.l.r T5_3.l.r ([0, 4610406174272213718, 739, 739, 739, 4573831994177229842, 4492670358171685946, 4303184742196450706, 4258095909377676706, 739, 739, 739, 739, 4600792053733929910, 791, 4339152009581040962, 739, 4430635842482606606, 4610780007999377798, 4610388521990157078, 4610291773749687054, 9, 4610159892509102870, 4537794366722282570, 4465648734637659242, 4547747179599073582, 4574698443138126086, 4610318204894687886, 739, 4583164682965365438, 4592092717533819574, 4573770438798218214, 4510649598129214462] ++ tail) = some tail from by
      intro tail
      rfl) suffix2159
  | decide +kernel

theorem ok_root_1_0_3_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.r T3_1.r.l T4_0.l.l T5_3.l.l suffix2159 = some suffix2160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.r T3_1.r.l T4_0.l.l T5_3.l.l ([2976508749560774894] ++ tail) = some tail from by
      intro tail
      rfl) suffix2160
  | decide +kernel

theorem ok_root_1_0_3_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.r T3_1.r.l T4_0.l.l T5_3.l.r suffix2160 = some suffix2161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.r T3_1.r.l T4_0.l.l T5_3.l.r ([2814308919347126278] ++ tail) = some tail from by
      intro tail
      rfl) suffix2161
  | decide +kernel

theorem ok_root_1_0_3_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.r T3_1.r.l T4_0.l.r T5_3.l.l suffix2161 = some suffix2194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.r T3_1.r.l T4_0.l.r T5_3.l.l ([0, 423, 739, 423, 423, 891, 891, 423, 423, 891, 891, 423, 423, 891, 891, 423, 423, 423, 2769712035882836246, 423, 423, 3683459829610537294, 3746589483720155310, 423, 423, 891, 1459, 423, 423, 891, 891, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix2194
  | decide +kernel

theorem ok_root_1_0_3_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.r T3_1.r.l T4_0.l.r T5_3.l.r suffix2194 = some suffix2227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.r T3_1.r.l T4_0.l.r T5_3.l.r ([0, 739, 739, 423, 739, 739, 739, 739, 739, 739, 739, 739, 739, 891, 739, 739, 739, 1459, 847, 423, 739, 3809701554250416134, 3746563190156738566, 423, 739, 1459, 1459, 423, 739, 3692423194705838086, 1459, 1459, 739] ++ tail) = some tail from by
      intro tail
      rfl) suffix2227
  | decide +kernel

theorem ok_root_1_0_3_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.r T3_1.r.r T4_0.l.l T5_3.l.l suffix2227 = some suffix2228 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.r T3_1.r.r T4_0.l.l T5_3.l.l ([4133204684310757846] ++ tail) = some tail from by
      intro tail
      rfl) suffix2228
  | decide +kernel

theorem ok_root_1_0_3_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.r T3_1.r.r T4_0.l.l T5_3.l.r suffix2228 = some suffix2229 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.r T3_1.r.r T4_0.l.l T5_3.l.r ([4223285731018002542] ++ tail) = some tail from by
      intro tail
      rfl) suffix2229
  | decide +kernel

theorem ok_root_1_0_3_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.r T3_1.r.r T4_0.l.r T5_3.l.l suffix2229 = some suffix2260 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.r T3_1.r.r T4_0.l.r T5_3.l.l ([0, 891, 891, 423, 891, 891, 4582786451292410734, 891, 4411192097290327274, 891, 891, 891, 891, 891, 791, 891, 891, 9, 4502693573959594214, 423, 423, 9, 9, 4555756057451926422, 891, 891, 423, 891, 9, 891, 891] ++ tail) = some tail from by
      intro tail
      rfl) suffix2260
  | decide +kernel

theorem ok_root_1_0_3_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.r T3_1.r.r T4_0.l.r T5_3.l.r suffix2260 = some suffix2293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.r T3_1.r.r T4_0.l.r T5_3.l.r ([0, 791, 739, 739, 739, 791, 791, 791, 739, 791, 791, 739, 739, 791, 791, 791, 791, 4547694437509779614, 4538616869678559366, 4583235051785081358, 739, 4583120702600958558, 4592066329338688086, 4582733674851636102, 4564666465550078854, 4529636058652692518, 4511568883736023046, 4556160677571858846, 4547118294070808950, 4592101513668940286, 4601055936474542566, 4591705689818215214, 4609684904047825686] ++ tail) = some tail from by
      intro tail
      rfl) suffix2293
  | decide +kernel

theorem ok_root_1_0_3_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.l T3_1.r.l T4_0.l.l T5_3.l.l suffix2293 = some suffix2294 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.l T3_1.r.l T4_0.l.l T5_3.l.l ([3057520250899071822] ++ tail) = some tail from by
      intro tail
      rfl) suffix2294
  | decide +kernel

theorem ok_root_1_0_3_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.l T3_1.r.l T4_0.l.l T5_3.l.r suffix2294 = some suffix2295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.l T3_1.r.l T4_0.l.l T5_3.l.r ([3129912345579856206] ++ tail) = some tail from by
      intro tail
      rfl) suffix2295
  | decide +kernel

theorem ok_root_1_0_3_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.l T3_1.r.l T4_0.l.r T5_3.l.l suffix2295 = some suffix2296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.l T3_1.r.l T4_0.l.r T5_3.l.l ([3210721536778765294] ++ tail) = some tail from by
      intro tail
      rfl) suffix2296
  | decide +kernel

theorem ok_root_1_0_3_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.l T3_1.r.l T4_0.l.r T5_3.l.r suffix2296 = some suffix2297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.l T3_1.r.l T4_0.l.r T5_3.l.r ([3319151241843540462] ++ tail) = some tail from by
      intro tail
      rfl) suffix2297
  | decide +kernel

theorem ok_root_1_0_3_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.l T3_1.r.r T4_0.l.l T5_3.l.l suffix2297 = some suffix2297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.l T3_1.r.r T4_0.l.l T5_3.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2297
  | decide +kernel

theorem ok_root_1_0_3_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.l T3_1.r.r T4_0.l.l T5_3.l.r suffix2297 = some suffix2297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.l T3_1.r.r T4_0.l.l T5_3.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2297
  | decide +kernel

theorem ok_root_1_0_3_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.l T3_1.r.r T4_0.l.r T5_3.l.l suffix2297 = some suffix2298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.l T3_1.r.r T4_0.l.r T5_3.l.l ([4052192083460588634] ++ tail) = some tail from by
      intro tail
      rfl) suffix2298
  | decide +kernel

theorem ok_root_1_0_3_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.l T3_1.r.r T4_0.l.r T5_3.l.r suffix2298 = some suffix2299 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.l T3_1.r.r T4_0.l.r T5_3.l.r ([4493747638118183558] ++ tail) = some tail from by
      intro tail
      rfl) suffix2299
  | decide +kernel

theorem ok_root_1_0_3_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.r T3_1.r.l T4_0.l.l T5_3.l.l suffix2299 = some suffix2300 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.r T3_1.r.l T4_0.l.l T5_3.l.l ([3219755811507609678] ++ tail) = some tail from by
      intro tail
      rfl) suffix2300
  | decide +kernel

theorem ok_root_1_0_3_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.r T3_1.r.l T4_0.l.l T5_3.l.r suffix2300 = some suffix2301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.r T3_1.r.l T4_0.l.l T5_3.l.r ([3066448741136752646] ++ tail) = some tail from by
      intro tail
      rfl) suffix2301
  | decide +kernel

theorem ok_root_1_0_3_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.r T3_1.r.l T4_0.l.r T5_3.l.l suffix2301 = some suffix2302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.r T3_1.r.l T4_0.l.r T5_3.l.l ([3463002882044280846] ++ tail) = some tail from by
      intro tail
      rfl) suffix2302
  | decide +kernel

theorem ok_root_1_0_3_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.r T3_1.r.l T4_0.l.r T5_3.l.r suffix2302 = some suffix2303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.r T3_1.r.l T4_0.l.r T5_3.l.r ([3228560666942193670] ++ tail) = some tail from by
      intro tail
      rfl) suffix2303
  | decide +kernel

theorem ok_root_1_0_3_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_0.l.l T5_3.l.l suffix2303 = some suffix2303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_0.l.l T5_3.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2303
  | decide +kernel

theorem ok_root_1_0_3_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_0.l.l T5_3.l.r suffix2303 = some suffix2303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_0.l.l T5_3.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2303
  | decide +kernel

theorem ok_root_1_0_3_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_0.l.r T5_3.l.l suffix2303 = some suffix2304 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_0.l.r T5_3.l.l ([4421470227654525278] ++ tail) = some tail from by
      intro tail
      rfl) suffix2304
  | decide +kernel

theorem ok_root_1_0_3_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_0.l.r T5_3.l.r suffix2304 = some suffix2305 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_0.l.r T5_3.l.r ([4538581642424053766] ++ tail) = some tail from by
      intro tail
      rfl) suffix2305
  | decide +kernel

theorem ok_root_1_0_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.r.v).add T4_0.l.v).add T5_3.l.v) T1_5.l T2_6.l T3_1.r T4_0.l T5_3.l suffix2030 = some suffix2305 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_6.l T3_1.r T4_0.l T5_3.l suffix2031 = some suffix2305
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2293)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2159)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2099)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2033)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2032)
            · exact ok_root_1_0_3_b4_b0
            · exact ok_root_1_0_3_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2066)
            · exact ok_root_1_0_3_b4_b2
            · exact ok_root_1_0_3_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2101)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2100)
            · exact ok_root_1_0_3_b4_b4
            · exact ok_root_1_0_3_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2126)
            · exact ok_root_1_0_3_b4_b6
            · exact ok_root_1_0_3_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2227)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2161)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2160)
            · exact ok_root_1_0_3_b4_b8
            · exact ok_root_1_0_3_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2194)
            · exact ok_root_1_0_3_b4_b10
            · exact ok_root_1_0_3_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2229)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2228)
            · exact ok_root_1_0_3_b4_b12
            · exact ok_root_1_0_3_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2260)
            · exact ok_root_1_0_3_b4_b14
            · exact ok_root_1_0_3_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2299)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2297)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2295)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2294)
            · exact ok_root_1_0_3_b4_b16
            · exact ok_root_1_0_3_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2296)
            · exact ok_root_1_0_3_b4_b18
            · exact ok_root_1_0_3_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2297)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2297)
            · exact ok_root_1_0_3_b4_b20
            · exact ok_root_1_0_3_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2298)
            · exact ok_root_1_0_3_b4_b22
            · exact ok_root_1_0_3_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2303)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2301)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2300)
            · exact ok_root_1_0_3_b4_b24
            · exact ok_root_1_0_3_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2302)
            · exact ok_root_1_0_3_b4_b26
            · exact ok_root_1_0_3_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2303)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2303)
            · exact ok_root_1_0_3_b4_b28
            · exact ok_root_1_0_3_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2304)
            · exact ok_root_1_0_3_b4_b30
            · exact ok_root_1_0_3_b4_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_06
