import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_05.Part009

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_6_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.r.v).add T4_6.l.v).add T5_7.l.v) T1_10.r T2_5.r T3_8.r T4_6.l T5_7.l suffix10410 = some suffix11450 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_5.r T3_8.r T4_6.l T5_7.l suffix10411 = some suffix11450
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10939)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10675)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10543)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10477)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10444)
            · exact ok_root_8_6_7_b28_b0
            · exact ok_root_8_6_7_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10510)
            · exact ok_root_8_6_7_b28_b2
            · exact ok_root_8_6_7_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10609)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10576)
            · exact ok_root_8_6_7_b28_b4
            · exact ok_root_8_6_7_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10642)
            · exact ok_root_8_6_7_b28_b6
            · exact ok_root_8_6_7_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10807)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10741)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10708)
            · exact ok_root_8_6_7_b28_b8
            · exact ok_root_8_6_7_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10774)
            · exact ok_root_8_6_7_b28_b10
            · exact ok_root_8_6_7_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10840)
            · exact ok_root_8_6_7_b28_b12
            · exact ok_root_8_6_7_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10906)
            · exact ok_root_8_6_7_b28_b14
            · exact ok_root_8_6_7_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11198)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11066)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11002)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10972)
            · exact ok_root_8_6_7_b28_b16
            · exact ok_root_8_6_7_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11035)
            · exact ok_root_8_6_7_b28_b18
            · exact ok_root_8_6_7_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11132)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11099)
            · exact ok_root_8_6_7_b28_b20
            · exact ok_root_8_6_7_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11165)
            · exact ok_root_8_6_7_b28_b22
            · exact ok_root_8_6_7_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11318)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11255)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11228)
            · exact ok_root_8_6_7_b28_b24
            · exact ok_root_8_6_7_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11286)
            · exact ok_root_8_6_7_b28_b26
            · exact ok_root_8_6_7_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11384)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11351)
            · exact ok_root_8_6_7_b28_b28
            · exact ok_root_8_6_7_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11417)
            · exact ok_root_8_6_7_b28_b30
            · exact ok_root_8_6_7_b28_b31

theorem ok_root_8_6_7_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.l.l T5_7.r.l suffix11451 = some suffix11473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.l.l T5_7.r.l ([0, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655] ++ tail) = some tail from by
      intro tail
      rfl) suffix11473
  | decide +kernel

theorem ok_root_8_6_7_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.l.l T5_7.r.r suffix11473 = some suffix11473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.l.l T5_7.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11473
  | decide +kernel

theorem ok_root_8_6_7_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.l.r T5_7.r.l suffix11473 = some suffix11491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.l.r T5_7.r.l ([0, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 1151, 655, 655, 655, 655] ++ tail) = some tail from by
      intro tail
      rfl) suffix11491
  | decide +kernel

theorem ok_root_8_6_7_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.l.r T5_7.r.r suffix11491 = some suffix11491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.l.r T5_7.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11491
  | decide +kernel

theorem ok_root_8_6_7_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.l.l T5_7.r.l suffix11491 = some suffix11524 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.l.l T5_7.r.l ([0, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 103, 655] ++ tail) = some tail from by
      intro tail
      rfl) suffix11524
  | decide +kernel

theorem ok_root_8_6_7_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.l.l T5_7.r.r suffix11524 = some suffix11525 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.l.l T5_7.r.r ([95455199014107378] ++ tail) = some tail from by
      intro tail
      rfl) suffix11525
  | decide +kernel

theorem ok_root_8_6_7_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.l.r T5_7.r.l suffix11525 = some suffix11558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.l.r T5_7.r.l ([0, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655] ++ tail) = some tail from by
      intro tail
      rfl) suffix11558
  | decide +kernel

theorem ok_root_8_6_7_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.l.r T5_7.r.r suffix11558 = some suffix11559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.l.r T5_7.r.r ([6477778097674898] ++ tail) = some tail from by
      intro tail
      rfl) suffix11559
  | decide +kernel

theorem ok_root_8_6_7_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.l.l T5_7.r.l suffix11559 = some suffix11581 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.l.l T5_7.r.l ([0, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655] ++ tail) = some tail from by
      intro tail
      rfl) suffix11581
  | decide +kernel

theorem ok_root_8_6_7_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.l.l T5_7.r.r suffix11581 = some suffix11582 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.l.l T5_7.r.r ([1495203277445917394] ++ tail) = some tail from by
      intro tail
      rfl) suffix11582
  | decide +kernel

theorem ok_root_8_6_7_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.l.r T5_7.r.l suffix11582 = some suffix11605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.l.r T5_7.r.l ([0, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 1151, 655, 655, 655, 655, 655, 655, 655, 655, 655] ++ tail) = some tail from by
      intro tail
      rfl) suffix11605
  | decide +kernel

theorem ok_root_8_6_7_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.l.r T5_7.r.r suffix11605 = some suffix11606 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.l.r T5_7.r.r ([248577421311442886] ++ tail) = some tail from by
      intro tail
      rfl) suffix11606
  | decide +kernel

theorem ok_root_8_6_7_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.l.l T5_7.r.l suffix11606 = some suffix11639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.l.l T5_7.r.l ([0, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 103, 655, 103, 655, 655, 655, 655, 655, 655, 655, 103, 655] ++ tail) = some tail from by
      intro tail
      rfl) suffix11639
  | decide +kernel

theorem ok_root_8_6_7_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.l.l T5_7.r.r suffix11639 = some suffix11640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.l.l T5_7.r.r ([923246562999118530] ++ tail) = some tail from by
      intro tail
      rfl) suffix11640
  | decide +kernel

theorem ok_root_8_6_7_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.l.r T5_7.r.l suffix11640 = some suffix11673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.l.r T5_7.r.l ([0, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 103, 655, 655, 655, 655, 655, 655, 655, 103, 655, 655, 655] ++ tail) = some tail from by
      intro tail
      rfl) suffix11673
  | decide +kernel

theorem ok_root_8_6_7_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.l.r T5_7.r.r suffix11673 = some suffix11674 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.l.r T5_7.r.r ([5818328500063734] ++ tail) = some tail from by
      intro tail
      rfl) suffix11674
  | decide +kernel

theorem ok_root_8_6_7_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.l.l T5_7.r.l suffix11674 = some suffix11681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.l.l T5_7.r.l ([0, 655, 655, 655, 655, 655, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix11681
  | decide +kernel

theorem ok_root_8_6_7_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.l.l T5_7.r.r suffix11681 = some suffix11681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.l.l T5_7.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11681
  | decide +kernel

theorem ok_root_8_6_7_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.l.r T5_7.r.l suffix11681 = some suffix11691 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.l.r T5_7.r.l ([0, 655, 1151, 1151, 655, 655, 655, 1151, 1151, 1151] ++ tail) = some tail from by
      intro tail
      rfl) suffix11691
  | decide +kernel

theorem ok_root_8_6_7_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.l.r T5_7.r.r suffix11691 = some suffix11691 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.l.r T5_7.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11691
  | decide +kernel

theorem ok_root_8_6_7_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.l.l T5_7.r.l suffix11691 = some suffix11718 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.l.l T5_7.r.l ([0, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 103, 655, 103, 655, 454995502786646462, 977289708427768046, 603, 212196946712867582, 655, 655, 655, 655, 655, 103, 655] ++ tail) = some tail from by
      intro tail
      rfl) suffix11718
  | decide +kernel

theorem ok_root_8_6_7_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.l.l T5_7.r.r suffix11718 = some suffix11719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.l.l T5_7.r.r ([355801961216882290] ++ tail) = some tail from by
      intro tail
      rfl) suffix11719
  | decide +kernel

theorem ok_root_8_6_7_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.l.r T5_7.r.l suffix11719 = some suffix11750 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.l.r T5_7.r.l ([0, 655, 655, 655, 6627286215710698, 603, 655, 655, 655, 655, 655, 655, 655, 103, 655, 655, 655, 603, 1151, 603, 5611716469355714, 603, 6169993003202170, 655, 655, 1151, 1151, 103, 655, 603, 655] ++ tail) = some tail from by
      intro tail
      rfl) suffix11750
  | decide +kernel

theorem ok_root_8_6_7_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.l.r T5_7.r.r suffix11750 = some suffix11751 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.l.r T5_7.r.r ([5686225083521146] ++ tail) = some tail from by
      intro tail
      rfl) suffix11751
  | decide +kernel

theorem ok_root_8_6_7_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.l.l T5_7.r.l suffix11751 = some suffix11758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.l.l T5_7.r.l ([0, 655, 655, 655, 655, 655, 655] ++ tail) = some tail from by
      intro tail
      rfl) suffix11758
  | decide +kernel

theorem ok_root_8_6_7_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.l.l T5_7.r.r suffix11758 = some suffix11758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.l.l T5_7.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11758
  | decide +kernel

theorem ok_root_8_6_7_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.l.r T5_7.r.l suffix11758 = some suffix11774 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.l.r T5_7.r.l ([0, 1151, 1151, 655, 655, 655, 655, 1151, 655, 655, 655, 655, 1151, 1151, 1151, 1151] ++ tail) = some tail from by
      intro tail
      rfl) suffix11774
  | decide +kernel

theorem ok_root_8_6_7_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.l.r T5_7.r.r suffix11774 = some suffix11775 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.l.r T5_7.r.r ([995303529846659754] ++ tail) = some tail from by
      intro tail
      rfl) suffix11775
  | decide +kernel

theorem ok_root_8_6_7_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.l.l T5_7.r.l suffix11775 = some suffix11800 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.l.l T5_7.r.l ([0, 655, 655, 655, 103, 655, 103, 655, 655, 655, 655, 103, 655, 103, 655, 655, 655, 655, 103, 103, 655, 655, 103, 103, 655] ++ tail) = some tail from by
      intro tail
      rfl) suffix11800
  | decide +kernel

theorem ok_root_8_6_7_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.l.l T5_7.r.r suffix11800 = some suffix11801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.l.l T5_7.r.r ([1567260614666692586] ++ tail) = some tail from by
      intro tail
      rfl) suffix11801
  | decide +kernel

theorem ok_root_8_6_7_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.l.r T5_7.r.l suffix11801 = some suffix11834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.l.r T5_7.r.l ([0, 655, 655, 655, 655, 103, 655, 103, 655, 655, 655, 655, 655, 103, 655, 103, 655, 655, 655, 655, 655, 103, 655, 103, 655, 655, 655, 655, 655, 103, 103, 103, 655] ++ tail) = some tail from by
      intro tail
      rfl) suffix11834
  | decide +kernel

theorem ok_root_8_6_7_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.l.r T5_7.r.r suffix11834 = some suffix11835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.l.r T5_7.r.r ([256713629204077202] ++ tail) = some tail from by
      intro tail
      rfl) suffix11835
  | decide +kernel

theorem ok_root_8_6_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.r.v).add T4_6.l.v).add T5_7.r.v) T1_10.r T2_5.r T3_8.r T4_6.l T5_7.r suffix11450 = some suffix11835 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_5.r T3_8.r T4_6.l T5_7.r suffix11451 = some suffix11835
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11674)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11559)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11491)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11473)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11473)
            · exact ok_root_8_6_7_b29_b0
            · exact ok_root_8_6_7_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11491)
            · exact ok_root_8_6_7_b29_b2
            · exact ok_root_8_6_7_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11525)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11524)
            · exact ok_root_8_6_7_b29_b4
            · exact ok_root_8_6_7_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11558)
            · exact ok_root_8_6_7_b29_b6
            · exact ok_root_8_6_7_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11606)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11582)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11581)
            · exact ok_root_8_6_7_b29_b8
            · exact ok_root_8_6_7_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11605)
            · exact ok_root_8_6_7_b29_b10
            · exact ok_root_8_6_7_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11640)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11639)
            · exact ok_root_8_6_7_b29_b12
            · exact ok_root_8_6_7_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11673)
            · exact ok_root_8_6_7_b29_b14
            · exact ok_root_8_6_7_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11751)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11691)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11681)
            · exact ok_root_8_6_7_b29_b16
            · exact ok_root_8_6_7_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11691)
            · exact ok_root_8_6_7_b29_b18
            · exact ok_root_8_6_7_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11719)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11718)
            · exact ok_root_8_6_7_b29_b20
            · exact ok_root_8_6_7_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11750)
            · exact ok_root_8_6_7_b29_b22
            · exact ok_root_8_6_7_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11775)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11758)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11758)
            · exact ok_root_8_6_7_b29_b24
            · exact ok_root_8_6_7_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11774)
            · exact ok_root_8_6_7_b29_b26
            · exact ok_root_8_6_7_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11800)
            · exact ok_root_8_6_7_b29_b28
            · exact ok_root_8_6_7_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11834)
            · exact ok_root_8_6_7_b29_b30
            · exact ok_root_8_6_7_b29_b31

theorem ok_root_8_6_7_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.r.l T5_7.l.l suffix11836 = some suffix11864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.r.l T5_7.l.l ([0, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 603, 603, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151] ++ tail) = some tail from by
      intro tail
      rfl) suffix11864
  | decide +kernel

theorem ok_root_8_6_7_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.r.l T5_7.l.r suffix11864 = some suffix11886 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.r.l T5_7.l.r ([0, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151] ++ tail) = some tail from by
      intro tail
      rfl) suffix11886
  | decide +kernel

theorem ok_root_8_6_7_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.r.r T5_7.l.l suffix11886 = some suffix11887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.r.r T5_7.l.l ([2463122654310476682] ++ tail) = some tail from by
      intro tail
      rfl) suffix11887
  | decide +kernel

theorem ok_root_8_6_7_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.r.r T5_7.l.r suffix11887 = some suffix11888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.r.r T5_7.l.r ([1805175690818505602] ++ tail) = some tail from by
      intro tail
      rfl) suffix11888
  | decide +kernel

theorem ok_root_8_6_7_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.r.l T5_7.l.l suffix11888 = some suffix11921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.r.l T5_7.l.l ([0, 1151, 1151, 1151, 1151, 983, 1151, 1347, 1151, 1151, 1151, 1151, 1151, 983, 1151, 1151, 1151, 603, 603, 1151, 1151, 603, 603, 1151, 1151, 603, 603, 1151, 1151, 603, 603, 1151, 1151] ++ tail) = some tail from by
      intro tail
      rfl) suffix11921
  | decide +kernel

theorem ok_root_8_6_7_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.r.l T5_7.l.r suffix11921 = some suffix11954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.r.l T5_7.l.r ([0, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 655, 1151, 1151, 1151, 655, 1151, 1151, 603, 1151, 1151, 1151, 603, 1151, 1151, 1151, 1151, 655, 1151, 1151, 603, 655, 1151, 1151] ++ tail) = some tail from by
      intro tail
      rfl) suffix11954
  | decide +kernel

theorem ok_root_8_6_7_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.r.r T5_7.l.l suffix11954 = some suffix11955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.r.r T5_7.l.l ([2238092206523239454] ++ tail) = some tail from by
      intro tail
      rfl) suffix11955
  | decide +kernel

theorem ok_root_8_6_7_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.r.r T5_7.l.r suffix11955 = some suffix11956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.r.r T5_7.l.r ([1444993351054560262] ++ tail) = some tail from by
      intro tail
      rfl) suffix11956
  | decide +kernel

theorem ok_root_8_6_7_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.r.l T5_7.l.l suffix11956 = some suffix11957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.r.l T5_7.l.l ([3467380291630845350] ++ tail) = some tail from by
      intro tail
      rfl) suffix11957
  | decide +kernel

theorem ok_root_8_6_7_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.r.l T5_7.l.r suffix11957 = some suffix11974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.r.l T5_7.l.r ([0, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151] ++ tail) = some tail from by
      intro tail
      rfl) suffix11974
  | decide +kernel

theorem ok_root_8_6_7_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.r.r T5_7.l.l suffix11974 = some suffix11974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.r.r T5_7.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11974
  | decide +kernel

theorem ok_root_8_6_7_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.r.r T5_7.l.r suffix11974 = some suffix11975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.r.r T5_7.l.r ([2363788457414937846] ++ tail) = some tail from by
      intro tail
      rfl) suffix11975
  | decide +kernel

theorem ok_root_8_6_7_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.r.l T5_7.l.l suffix11975 = some suffix12004 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.r.l T5_7.l.l ([0, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151] ++ tail) = some tail from by
      intro tail
      rfl) suffix12004
  | decide +kernel

theorem ok_root_8_6_7_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.r.l T5_7.l.r suffix12004 = some suffix12037 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.r.l T5_7.l.r ([0, 1151, 655, 1151, 1151, 655, 655, 1151, 1151, 1151, 655, 1151, 1151, 1151, 655, 1151, 1151, 1151, 655, 1151, 1151, 1151, 655, 1151, 1151, 1151, 655, 1151, 1151, 1151, 655, 1151, 1151] ++ tail) = some tail from by
      intro tail
      rfl) suffix12037
  | decide +kernel

theorem ok_root_8_6_7_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.r.r T5_7.l.l suffix12037 = some suffix12038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.r.r T5_7.l.l ([2976875123339578838] ++ tail) = some tail from by
      intro tail
      rfl) suffix12038
  | decide +kernel

theorem ok_root_8_6_7_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.r.r T5_7.l.r suffix12038 = some suffix12039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.r.r T5_7.l.r ([2093704464117616030] ++ tail) = some tail from by
      intro tail
      rfl) suffix12039
  | decide +kernel

theorem ok_root_8_6_7_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.r.l T5_7.l.l suffix12039 = some suffix12067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.r.l T5_7.l.l ([0, 1151, 1151, 1151, 1151, 603, 603, 1151, 1151, 1151, 1151, 1151, 603, 603, 1151, 1151, 1151, 1151, 603, 603, 1151, 1151, 1151, 1151, 603, 603, 1151, 1151] ++ tail) = some tail from by
      intro tail
      rfl) suffix12067
  | decide +kernel

theorem ok_root_8_6_7_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.r.l T5_7.l.r suffix12067 = some suffix12086 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.r.l T5_7.l.r ([0, 1151, 603, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 603, 1151, 1151, 603, 1151, 1151, 1151] ++ tail) = some tail from by
      intro tail
      rfl) suffix12086
  | decide +kernel

theorem ok_root_8_6_7_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.r.r T5_7.l.l suffix12086 = some suffix12087 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.r.r T5_7.l.l ([2778558247163652634] ++ tail) = some tail from by
      intro tail
      rfl) suffix12087
  | decide +kernel

theorem ok_root_8_6_7_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.r.r T5_7.l.r suffix12087 = some suffix12088 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.r.r T5_7.l.r ([1580267726909414146] ++ tail) = some tail from by
      intro tail
      rfl) suffix12088
  | decide +kernel

theorem ok_root_8_6_7_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.r.l T5_7.l.l suffix12088 = some suffix12121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.r.l T5_7.l.l ([0, 603, 603, 1151, 1151, 603, 603, 1151, 603, 603, 603, 1151, 1151, 603, 603, 1151, 1151, 603, 603, 1151, 603, 603, 603, 603, 603, 603, 603, 1151, 1151, 603, 603, 1151, 603] ++ tail) = some tail from by
      intro tail
      rfl) suffix12121
  | decide +kernel

theorem ok_root_8_6_7_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.r.l T5_7.l.r suffix12121 = some suffix12154 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.r.l T5_7.l.r ([0, 603, 603, 1151, 1151, 603, 603, 1151, 1151, 603, 1151, 1151, 1151, 603, 603, 1151, 1151, 603, 603, 1151, 1151, 603, 603, 603, 1151, 603, 603, 1151, 1151, 603, 603, 603, 1151] ++ tail) = some tail from by
      intro tail
      rfl) suffix12154
  | decide +kernel

theorem ok_root_8_6_7_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.r.r T5_7.l.l suffix12154 = some suffix12155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.r.r T5_7.l.l ([2481479010138909282] ++ tail) = some tail from by
      intro tail
      rfl) suffix12155
  | decide +kernel

theorem ok_root_8_6_7_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.r.r T5_7.l.r suffix12155 = some suffix12156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.r.r T5_7.l.r ([954487349750094746] ++ tail) = some tail from by
      intro tail
      rfl) suffix12156
  | decide +kernel

theorem ok_root_8_6_7_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.r.l T5_7.l.l suffix12156 = some suffix12170 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.r.l T5_7.l.l ([0, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151] ++ tail) = some tail from by
      intro tail
      rfl) suffix12170
  | decide +kernel

theorem ok_root_8_6_7_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.r.l T5_7.l.r suffix12170 = some suffix12189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.r.l T5_7.l.r ([0, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151] ++ tail) = some tail from by
      intro tail
      rfl) suffix12189
  | decide +kernel

theorem ok_root_8_6_7_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.r.r T5_7.l.l suffix12189 = some suffix12190 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.r.r T5_7.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix12190
  | decide +kernel

theorem ok_root_8_6_7_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.r.r T5_7.l.r suffix12190 = some suffix12191 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.r.r T5_7.l.r ([2616129593214102774] ++ tail) = some tail from by
      intro tail
      rfl) suffix12191
  | decide +kernel

theorem ok_root_8_6_7_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.r.l T5_7.l.l suffix12191 = some suffix12221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.r.l T5_7.l.l ([0, 1151, 603, 1151, 1151, 603, 603, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 603, 603, 1151, 1151, 603, 603, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151] ++ tail) = some tail from by
      intro tail
      rfl) suffix12221
  | decide +kernel

theorem ok_root_8_6_7_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.r.l T5_7.l.r suffix12221 = some suffix12254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.r.l T5_7.l.r ([0, 1151, 1151, 1151, 1151, 603, 655, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 655, 1151, 1151, 603, 1151, 1151, 1151, 603, 603, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 103, 1151, 1151] ++ tail) = some tail from by
      intro tail
      rfl) suffix12254
  | decide +kernel

theorem ok_root_8_6_7_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.r.r T5_7.l.l suffix12254 = some suffix12255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.r.r T5_7.l.l ([3093176903324887778] ++ tail) = some tail from by
      intro tail
      rfl) suffix12255
  | decide +kernel

theorem ok_root_8_6_7_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.r.r T5_7.l.r suffix12255 = some suffix12256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.r.r T5_7.l.r ([2220041524457557430] ++ tail) = some tail from by
      intro tail
      rfl) suffix12256
  | decide +kernel

theorem ok_root_8_6_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.r.v).add T4_6.r.v).add T5_7.l.v) T1_10.r T2_5.r T3_8.r T4_6.r T5_7.l suffix11835 = some suffix12256 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_5.r T3_8.r T4_6.r T5_7.l suffix11836 = some suffix12256
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12039)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11956)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11888)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11886)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11864)
            · exact ok_root_8_6_7_b30_b0
            · exact ok_root_8_6_7_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11887)
            · exact ok_root_8_6_7_b30_b2
            · exact ok_root_8_6_7_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11921)
            · exact ok_root_8_6_7_b30_b4
            · exact ok_root_8_6_7_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11955)
            · exact ok_root_8_6_7_b30_b6
            · exact ok_root_8_6_7_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11975)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11974)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11957)
            · exact ok_root_8_6_7_b30_b8
            · exact ok_root_8_6_7_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11974)
            · exact ok_root_8_6_7_b30_b10
            · exact ok_root_8_6_7_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12037)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12004)
            · exact ok_root_8_6_7_b30_b12
            · exact ok_root_8_6_7_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12038)
            · exact ok_root_8_6_7_b30_b14
            · exact ok_root_8_6_7_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12156)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12088)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12086)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12067)
            · exact ok_root_8_6_7_b30_b16
            · exact ok_root_8_6_7_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12087)
            · exact ok_root_8_6_7_b30_b18
            · exact ok_root_8_6_7_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12154)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12121)
            · exact ok_root_8_6_7_b30_b20
            · exact ok_root_8_6_7_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12155)
            · exact ok_root_8_6_7_b30_b22
            · exact ok_root_8_6_7_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12191)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12189)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12170)
            · exact ok_root_8_6_7_b30_b24
            · exact ok_root_8_6_7_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12190)
            · exact ok_root_8_6_7_b30_b26
            · exact ok_root_8_6_7_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12254)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12221)
            · exact ok_root_8_6_7_b30_b28
            · exact ok_root_8_6_7_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12255)
            · exact ok_root_8_6_7_b30_b30
            · exact ok_root_8_6_7_b30_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_05
