import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_05.Part013

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_6_7_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.l.r T5_7.l.l suffix15602 = some suffix15635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.l.r T5_7.l.l ([0, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix15635
  | decide +kernel

theorem ok_root_9_6_7_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.l.r T5_7.l.r suffix15635 = some suffix15668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.l.r T5_7.l.r ([0, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix15668
  | decide +kernel

theorem ok_root_9_6_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.l.v).add T4_6.l.v).add T5_7.l.v) T1_10.r T2_5.r T3_9.l T4_6.l T5_7.l suffix14628 = some suffix15668 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_5.r T3_9.l T4_6.l T5_7.l suffix14629 = some suffix15668
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15145)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14890)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14761)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14695)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14662)
            · exact ok_root_9_6_7_b24_b0
            · exact ok_root_9_6_7_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14728)
            · exact ok_root_9_6_7_b24_b2
            · exact ok_root_9_6_7_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14826)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14793)
            · exact ok_root_9_6_7_b24_b4
            · exact ok_root_9_6_7_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14857)
            · exact ok_root_9_6_7_b24_b6
            · exact ok_root_9_6_7_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15022)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14956)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14923)
            · exact ok_root_9_6_7_b24_b8
            · exact ok_root_9_6_7_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14989)
            · exact ok_root_9_6_7_b24_b10
            · exact ok_root_9_6_7_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15082)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15049)
            · exact ok_root_9_6_7_b24_b12
            · exact ok_root_9_6_7_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15112)
            · exact ok_root_9_6_7_b24_b14
            · exact ok_root_9_6_7_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15407)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15277)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15211)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15178)
            · exact ok_root_9_6_7_b24_b16
            · exact ok_root_9_6_7_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15244)
            · exact ok_root_9_6_7_b24_b18
            · exact ok_root_9_6_7_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15341)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15308)
            · exact ok_root_9_6_7_b24_b20
            · exact ok_root_9_6_7_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15374)
            · exact ok_root_9_6_7_b24_b22
            · exact ok_root_9_6_7_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15539)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15473)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15440)
            · exact ok_root_9_6_7_b24_b24
            · exact ok_root_9_6_7_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15506)
            · exact ok_root_9_6_7_b24_b26
            · exact ok_root_9_6_7_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15602)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15569)
            · exact ok_root_9_6_7_b24_b28
            · exact ok_root_9_6_7_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15635)
            · exact ok_root_9_6_7_b24_b30
            · exact ok_root_9_6_7_b24_b31

theorem ok_root_9_6_7_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.l.l T5_7.r.l suffix15669 = some suffix15702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.l.l T5_7.r.l ([0, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 103, 655, 103, 655, 103, 655, 655, 655, 103, 655, 103, 655, 103, 655, 103, 655, 103, 655, 103, 655, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix15702
  | decide +kernel

theorem ok_root_9_6_7_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.l.l T5_7.r.r suffix15702 = some suffix15703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.l.l T5_7.r.r ([5809619594164338] ++ tail) = some tail from by
      intro tail
      rfl) suffix15703
  | decide +kernel

theorem ok_root_9_6_7_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.l.r T5_7.r.l suffix15703 = some suffix15736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.l.r T5_7.r.l ([0, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 103, 655, 655, 655, 655, 655, 655, 655, 103, 655, 655, 655, 103, 655, 103, 655, 103, 103, 103, 655] ++ tail) = some tail from by
      intro tail
      rfl) suffix15736
  | decide +kernel

theorem ok_root_9_6_7_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.l.r T5_7.r.r suffix15736 = some suffix15737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.l.r T5_7.r.r ([6635927739812338] ++ tail) = some tail from by
      intro tail
      rfl) suffix15737
  | decide +kernel

theorem ok_root_9_6_7_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.l.l T5_7.r.l suffix15737 = some suffix15766 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.l.l T5_7.r.l ([0, 6187714205930938, 13, 655, 21, 21, 655, 655, 103, 655, 5976823006836018, 13, 6662436513036226, 21, 5660206868157350, 13, 103, 21, 5783266287850406, 6319458041165290, 21, 103, 655, 103, 103, 103, 5611888536269814, 103, 6222804088673842] ++ tail) = some tail from by
      intro tail
      rfl) suffix15766
  | decide +kernel

theorem ok_root_9_6_7_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.l.l T5_7.r.r suffix15766 = some suffix15767 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.l.l T5_7.r.r ([6152426871482370] ++ tail) = some tail from by
      intro tail
      rfl) suffix15767
  | decide +kernel

theorem ok_root_9_6_7_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.l.r T5_7.r.l suffix15767 = some suffix15798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.l.r T5_7.r.l ([0, 7075560324004138, 21, 21, 21, 21, 21, 103, 655, 655, 655, 7172282937039274, 21, 21, 21, 103, 21, 7110693131336002, 21, 21, 21, 21, 21, 103, 103, 103, 103, 103, 103, 103, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix15798
  | decide +kernel

theorem ok_root_9_6_7_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.l.r T5_7.r.r suffix15798 = some suffix15799 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.l.r T5_7.r.r ([6750122606995826] ++ tail) = some tail from by
      intro tail
      rfl) suffix15799
  | decide +kernel

theorem ok_root_9_6_7_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.l.l T5_7.r.l suffix15799 = some suffix15832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.l.l T5_7.r.l ([0, 103, 655, 103, 655, 103, 655, 103, 655, 655, 655, 103, 655, 103, 655, 103, 655, 103, 655, 103, 103, 103, 103, 103, 103, 103, 655, 103, 103, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix15832
  | decide +kernel

theorem ok_root_9_6_7_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.l.l T5_7.r.r suffix15832 = some suffix15833 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.l.l T5_7.r.r ([464292972149066298] ++ tail) = some tail from by
      intro tail
      rfl) suffix15833
  | decide +kernel

theorem ok_root_9_6_7_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.l.r T5_7.r.l suffix15833 = some suffix15866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.l.r T5_7.r.l ([0, 103, 655, 655, 655, 103, 655, 103, 655, 103, 655, 655, 655, 103, 655, 103, 655, 103, 103, 103, 655, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix15866
  | decide +kernel

theorem ok_root_9_6_7_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.l.r T5_7.r.r suffix15866 = some suffix15898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.l.r T5_7.r.r ([0, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655] ++ tail) = some tail from by
      intro tail
      rfl) suffix15898
  | decide +kernel

theorem ok_root_9_6_7_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.l.l T5_7.r.l suffix15898 = some suffix15931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.l.l T5_7.r.l ([0, 103, 655, 103, 655, 646297331813578642, 122824243098539418, 103, 6530624000153634, 103, 655, 103, 655, 2152729297697060154, 923836056823162314, 103, 173124701584112666, 103, 103, 103, 103, 103, 464556855678702478, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix15931
  | decide +kernel

theorem ok_root_9_6_7_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.l.l T5_7.r.r suffix15931 = some suffix15932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.l.l T5_7.r.r ([131527977176779146] ++ tail) = some tail from by
      intro tail
      rfl) suffix15932
  | decide +kernel

theorem ok_root_9_6_7_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.l.r T5_7.r.l suffix15932 = some suffix15965 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.l.r T5_7.r.l ([0, 103, 655, 103, 655, 103, 7110787591014898, 103, 21, 103, 103, 103, 655, 103, 655, 103, 7932830515006862, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix15965
  | decide +kernel

theorem ok_root_9_6_7_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.l.r T5_7.r.r suffix15965 = some suffix15995 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.l.r T5_7.r.r ([0, 655, 655, 655, 21, 21, 655, 655, 655, 655, 7031717247167074, 21, 7532793394178994, 21, 655, 655, 655, 655, 21, 21, 21, 21, 103, 655, 103, 655, 103, 6495405209655394, 103, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix15995
  | decide +kernel

theorem ok_root_9_6_7_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.l.l T5_7.r.l suffix15995 = some suffix16026 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.l.l T5_7.r.l ([0, 103, 655, 103, 655, 103, 149384046365692662, 103, 655, 103, 655, 103, 103, 103, 103, 103, 103, 806153051478773862, 103, 113223307993453302, 103, 103, 5242470027694830, 103, 655, 103, 103, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix16026
  | decide +kernel

theorem ok_root_9_6_7_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.l.l T5_7.r.r suffix16026 = some suffix16027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.l.l T5_7.r.r ([40998588070188554] ++ tail) = some tail from by
      intro tail
      rfl) suffix16027
  | decide +kernel

theorem ok_root_9_6_7_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.l.r T5_7.r.l suffix16027 = some suffix16060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.l.r T5_7.r.l ([0, 103, 655, 655, 655, 103, 655, 103, 6679908314355690, 103, 103, 103, 655, 103, 103, 103, 103, 103, 5721590297507042, 603, 6222709448545930, 103, 5827066095940858, 103, 6284213396977306, 103, 103, 103, 103, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix16060
  | decide +kernel

theorem ok_root_9_6_7_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.l.r T5_7.r.r suffix16060 = some suffix16061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.l.r T5_7.r.r ([6037871378323498] ++ tail) = some tail from by
      intro tail
      rfl) suffix16061
  | decide +kernel

theorem ok_root_9_6_7_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.l.l T5_7.r.l suffix16061 = some suffix16087 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.l.l T5_7.r.l ([0, 103, 103, 5906256686101730, 131378444276453766, 103, 21, 103, 103, 103, 103, 103, 284386482363994702, 103, 103, 103, 103, 5400705170813718, 103, 103, 103, 103, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix16087
  | decide +kernel

theorem ok_root_9_6_7_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.l.l T5_7.r.r suffix16087 = some suffix16088 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.l.l T5_7.r.r ([5541279382656482] ++ tail) = some tail from by
      intro tail
      rfl) suffix16088
  | decide +kernel

theorem ok_root_9_6_7_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.l.r T5_7.r.l suffix16088 = some suffix16121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.l.r T5_7.r.l ([0, 103, 21, 103, 21, 103, 21, 103, 21, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 21, 103, 21, 103, 21, 103, 103, 103, 103, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix16121
  | decide +kernel

theorem ok_root_9_6_7_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.l.r T5_7.r.r suffix16121 = some suffix16122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.l.r T5_7.r.r ([6310387170555874] ++ tail) = some tail from by
      intro tail
      rfl) suffix16122
  | decide +kernel

theorem ok_root_9_6_7_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.l.l T5_7.r.l suffix16122 = some suffix16155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.l.l T5_7.r.l ([0, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix16155
  | decide +kernel

theorem ok_root_9_6_7_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.l.l T5_7.r.r suffix16155 = some suffix16156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.l.l T5_7.r.r ([1094383023327807338] ++ tail) = some tail from by
      intro tail
      rfl) suffix16156
  | decide +kernel

theorem ok_root_9_6_7_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.l.r T5_7.r.l suffix16156 = some suffix16189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.l.r T5_7.r.l ([0, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix16189
  | decide +kernel

theorem ok_root_9_6_7_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.l.r T5_7.r.r suffix16189 = some suffix16221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.l.r T5_7.r.r ([0, 655, 655, 655, 655, 103, 655, 103, 655, 655, 655, 655, 655, 103, 655, 103, 655, 655, 655, 655, 103, 655, 103, 655, 103, 655, 103, 655, 103, 655, 103, 655] ++ tail) = some tail from by
      intro tail
      rfl) suffix16221
  | decide +kernel

theorem ok_root_9_6_7_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.l.l T5_7.r.l suffix16221 = some suffix16254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.l.l T5_7.r.l ([0, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix16254
  | decide +kernel

theorem ok_root_9_6_7_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.l.l T5_7.r.r suffix16254 = some suffix16255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.l.l T5_7.r.r ([400864346368722602] ++ tail) = some tail from by
      intro tail
      rfl) suffix16255
  | decide +kernel

theorem ok_root_9_6_7_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.l.r T5_7.r.l suffix16255 = some suffix16288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.l.r T5_7.r.l ([0, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix16288
  | decide +kernel

theorem ok_root_9_6_7_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.l.r T5_7.r.r suffix16288 = some suffix16321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.l.r T5_7.r.r ([0, 103, 655, 103, 655, 103, 21, 103, 21, 103, 655, 103, 655, 103, 5932687704757962, 103, 103, 103, 5585379780023610, 103, 6161214148613850, 103, 21, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix16321
  | decide +kernel

theorem ok_root_9_6_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.l.v).add T4_6.l.v).add T5_7.r.v) T1_10.r T2_5.r T3_9.l T4_6.l T5_7.r suffix15668 = some suffix16321 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_5.r T3_9.l T4_6.l T5_7.r suffix15669 = some suffix16321
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15995)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15799)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15737)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15703)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15702)
            · exact ok_root_9_6_7_b25_b0
            · exact ok_root_9_6_7_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15736)
            · exact ok_root_9_6_7_b25_b2
            · exact ok_root_9_6_7_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15767)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15766)
            · exact ok_root_9_6_7_b25_b4
            · exact ok_root_9_6_7_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15798)
            · exact ok_root_9_6_7_b25_b6
            · exact ok_root_9_6_7_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15898)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15833)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15832)
            · exact ok_root_9_6_7_b25_b8
            · exact ok_root_9_6_7_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15866)
            · exact ok_root_9_6_7_b25_b10
            · exact ok_root_9_6_7_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15932)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15931)
            · exact ok_root_9_6_7_b25_b12
            · exact ok_root_9_6_7_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15965)
            · exact ok_root_9_6_7_b25_b14
            · exact ok_root_9_6_7_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16122)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16061)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16027)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16026)
            · exact ok_root_9_6_7_b25_b16
            · exact ok_root_9_6_7_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16060)
            · exact ok_root_9_6_7_b25_b18
            · exact ok_root_9_6_7_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16088)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16087)
            · exact ok_root_9_6_7_b25_b20
            · exact ok_root_9_6_7_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16121)
            · exact ok_root_9_6_7_b25_b22
            · exact ok_root_9_6_7_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16221)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16156)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16155)
            · exact ok_root_9_6_7_b25_b24
            · exact ok_root_9_6_7_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16189)
            · exact ok_root_9_6_7_b25_b26
            · exact ok_root_9_6_7_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16255)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16254)
            · exact ok_root_9_6_7_b25_b28
            · exact ok_root_9_6_7_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16288)
            · exact ok_root_9_6_7_b25_b30
            · exact ok_root_9_6_7_b25_b31

theorem ok_root_9_6_7_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.r.l T5_7.l.l suffix16322 = some suffix16354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.r.l T5_7.l.l ([0, 983, 983, 1347, 1347, 983, 983, 983, 983, 983, 983, 1347, 983, 983, 983, 983, 603, 603, 1347, 1347, 983, 983, 983, 983, 983, 603, 1347, 1151, 983, 983, 983, 983] ++ tail) = some tail from by
      intro tail
      rfl) suffix16354
  | decide +kernel

theorem ok_root_9_6_7_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.r.l T5_7.l.r suffix16354 = some suffix16387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.r.l T5_7.l.r ([0, 983, 368299810780613734, 1347, 665589982356384902, 983, 215186253902834822, 1347, 539498014652886190, 983, 655, 1347, 1062038373132455150, 983, 983, 983, 953952007845391638, 603, 1347, 1347, 323281415282936894, 983, 7796542739078034, 1347, 1347, 983, 655, 1151, 1151, 103, 103, 983, 1347] ++ tail) = some tail from by
      intro tail
      rfl) suffix16387
  | decide +kernel

theorem ok_root_9_6_7_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.r.r T5_7.l.l suffix16387 = some suffix16388 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.r.r T5_7.l.l ([1977076933600595118] ++ tail) = some tail from by
      intro tail
      rfl) suffix16388
  | decide +kernel

theorem ok_root_9_6_7_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.r.r T5_7.l.r suffix16388 = some suffix16389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.r.r T5_7.l.r ([1026308179420056734] ++ tail) = some tail from by
      intro tail
      rfl) suffix16389
  | decide +kernel

theorem ok_root_9_6_7_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.r.l T5_7.l.l suffix16389 = some suffix16400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.r.l T5_7.l.l ([0, 983, 983, 983, 983, 983, 983, 983, 983, 983, 983] ++ tail) = some tail from by
      intro tail
      rfl) suffix16400
  | decide +kernel

theorem ok_root_9_6_7_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.r.l T5_7.l.r suffix16400 = some suffix16429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.r.l T5_7.l.r ([0, 983, 983, 983, 21, 983, 983, 983, 983, 983, 836867230806691134, 983, 983, 983, 983, 983, 35077470360071318, 983, 983, 983, 21, 103, 103, 983, 983, 983, 103, 983, 983] ++ tail) = some tail from by
      intro tail
      rfl) suffix16429
  | decide +kernel

theorem ok_root_9_6_7_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.r.r T5_7.l.l suffix16429 = some suffix16430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.r.r T5_7.l.l ([1715868228470738110] ++ tail) = some tail from by
      intro tail
      rfl) suffix16430
  | decide +kernel

theorem ok_root_9_6_7_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.r.r T5_7.l.r suffix16430 = some suffix16431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.r.r T5_7.l.r ([468081788081294654] ++ tail) = some tail from by
      intro tail
      rfl) suffix16431
  | decide +kernel

theorem ok_root_9_6_7_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.r.l T5_7.l.l suffix16431 = some suffix16461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.r.l T5_7.l.l ([0, 983, 983, 1347, 1347, 983, 983, 983, 983, 983, 1347, 983, 983, 983, 983, 983, 1347, 1151, 983, 103, 983, 983, 983, 983, 1347, 1151, 983, 103, 983, 983] ++ tail) = some tail from by
      intro tail
      rfl) suffix16461
  | decide +kernel

theorem ok_root_9_6_7_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.r.l T5_7.l.r suffix16461 = some suffix16494 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.r.l T5_7.l.r ([0, 983, 655, 1151, 1151, 983, 655, 983, 1390967910920342966, 1151, 655, 1151, 1151, 983, 655, 1347, 1895572915468455574, 103, 103, 1151, 1151, 103, 103, 983, 1347, 103, 103, 1151, 1151, 103, 103, 983, 1151] ++ tail) = some tail from by
      intro tail
      rfl) suffix16494
  | decide +kernel

theorem ok_root_9_6_7_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.r.r T5_7.l.l suffix16494 = some suffix16495 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.r.r T5_7.l.l ([2814745682984234494] ++ tail) = some tail from by
      intro tail
      rfl) suffix16495
  | decide +kernel

theorem ok_root_9_6_7_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.r.r T5_7.l.r suffix16495 = some suffix16496 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.r.r T5_7.l.r ([1787635662856351318] ++ tail) = some tail from by
      intro tail
      rfl) suffix16496
  | decide +kernel

theorem ok_root_9_6_7_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.r.l T5_7.l.l suffix16496 = some suffix16512 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.r.l T5_7.l.l ([0, 983, 983, 983, 983, 983, 103, 983, 983, 983, 983, 983, 983, 103, 983, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix16512
  | decide +kernel

theorem ok_root_9_6_7_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.r.l T5_7.l.r suffix16512 = some suffix16543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.r.l T5_7.l.r ([0, 983, 983, 983, 983, 983, 983, 983, 983, 103, 983, 1823532930796424902, 983, 983, 983, 103, 103, 983, 983, 103, 103, 983, 983, 103, 103, 983, 103, 103, 103, 983, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix16543
  | decide +kernel

theorem ok_root_9_6_7_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.r.r T5_7.l.l suffix16543 = some suffix16544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.r.r T5_7.l.l ([2652616234047368702] ++ tail) = some tail from by
      intro tail
      rfl) suffix16544
  | decide +kernel

theorem ok_root_9_6_7_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.r.r T5_7.l.r suffix16544 = some suffix16545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.r.r T5_7.l.r ([1418586809786265382] ++ tail) = some tail from by
      intro tail
      rfl) suffix16545
  | decide +kernel

theorem ok_root_9_6_7_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.r.l T5_7.l.l suffix16545 = some suffix16578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.r.l T5_7.l.l ([0, 603, 603, 1347, 1347, 603, 603, 1347, 1347, 603, 603, 1347, 1151, 983, 103, 983, 983, 603, 603, 1347, 603, 603, 603, 1347, 1347, 603, 603, 1347, 603, 603, 103, 1347, 1347] ++ tail) = some tail from by
      intro tail
      rfl) suffix16578
  | decide +kernel

theorem ok_root_9_6_7_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.r.l T5_7.l.r suffix16578 = some suffix16611 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.r.l T5_7.l.r ([0, 603, 603, 1151, 1151, 603, 1347, 1347, 1347, 103, 103, 1151, 1151, 103, 103, 1347, 1347, 603, 603, 603, 1151, 603, 603, 1347, 1347, 103, 103, 603, 1151, 103, 103, 1347, 1151] ++ tail) = some tail from by
      intro tail
      rfl) suffix16611
  | decide +kernel

theorem ok_root_9_6_7_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.r.r T5_7.l.l suffix16611 = some suffix16612 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.r.r T5_7.l.l ([2157220017625164370] ++ tail) = some tail from by
      intro tail
      rfl) suffix16612
  | decide +kernel

theorem ok_root_9_6_7_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.r.r T5_7.l.r suffix16612 = some suffix16613 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.r.r T5_7.l.r ([324255093727476658] ++ tail) = some tail from by
      intro tail
      rfl) suffix16613
  | decide +kernel

theorem ok_root_9_6_7_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.r.l T5_7.l.l suffix16613 = some suffix16644 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.r.l T5_7.l.l ([0, 983, 983, 983, 983, 983, 983, 983, 983, 103, 983, 983, 983, 983, 983, 983, 983, 1347, 1347, 983, 983, 1347, 1347, 983, 103, 1347, 983, 983, 103, 983, 983] ++ tail) = some tail from by
      intro tail
      rfl) suffix16644
  | decide +kernel

theorem ok_root_9_6_7_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.r.l T5_7.l.r suffix16644 = some suffix16677 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.r.l T5_7.l.r ([0, 983, 1347, 1347, 1347, 983, 983, 983, 7690861092592402, 103, 103, 983, 1347, 103, 103, 983, 983, 1347, 103, 1347, 1347, 983, 6908246098360210, 1347, 1347, 103, 103, 1347, 103, 103, 103, 983, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix16677
  | decide +kernel

theorem ok_root_9_6_7_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.r.r T5_7.l.l suffix16677 = some suffix16678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.r.r T5_7.l.l ([1841968207198915106] ++ tail) = some tail from by
      intro tail
      rfl) suffix16678
  | decide +kernel

theorem ok_root_9_6_7_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.r.r T5_7.l.r suffix16678 = some suffix16702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.r.r T5_7.l.r ([0, 1347, 1347, 1347, 21, 1347, 1347, 1347, 1347, 1347, 1347, 1347, 1347, 7959047113292754, 1347, 7673200304569034, 1347, 1347, 1347, 1347, 1347, 1347, 1347, 1347] ++ tail) = some tail from by
      intro tail
      rfl) suffix16702
  | decide +kernel

theorem ok_root_9_6_7_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.r.l T5_7.l.l suffix16702 = some suffix16735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.r.l T5_7.l.l ([0, 983, 103, 1151, 1151, 983, 103, 983, 983, 1151, 103, 1151, 1151, 983, 103, 1347, 983, 603, 103, 1151, 1151, 983, 103, 1347, 1347, 1151, 103, 1151, 1151, 1347, 103, 1347, 1151] ++ tail) = some tail from by
      intro tail
      rfl) suffix16735
  | decide +kernel

theorem ok_root_9_6_7_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.r.l T5_7.l.r suffix16735 = some suffix16768 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.r.l T5_7.l.r ([0, 103, 103, 1151, 1151, 103, 103, 103, 103, 103, 103, 1151, 1151, 103, 103, 103, 103, 103, 103, 1151, 1151, 103, 103, 103, 103, 103, 103, 1151, 103, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix16768
  | decide +kernel

theorem ok_root_9_6_7_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.r.r T5_7.l.l suffix16768 = some suffix16769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.r.r T5_7.l.l ([2994238449103186706] ++ tail) = some tail from by
      intro tail
      rfl) suffix16769
  | decide +kernel

theorem ok_root_9_6_7_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.r.r T5_7.l.r suffix16769 = some suffix16799 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.r.r T5_7.l.r ([0, 1151, 1151, 1151, 1151, 1151, 1151, 1347, 1347, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1347, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151] ++ tail) = some tail from by
      intro tail
      rfl) suffix16799
  | decide +kernel

theorem ok_root_9_6_7_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.r.l T5_7.l.l suffix16799 = some suffix16831 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.r.l T5_7.l.l ([0, 983, 103, 983, 983, 983, 103, 983, 983, 983, 103, 983, 983, 983, 103, 983, 983, 103, 983, 983, 983, 103, 983, 983, 103, 103, 1347, 103, 983, 103, 983, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix16831
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_05
