import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell05_02.Part007

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_9_0_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.r.r T2_2.r.r T3_3.l.r T4_9.r.r T5_0.r.r suffix9763 = some suffix9764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.r.r T2_2.r.r T3_3.l.r T4_9.r.r T5_0.r.r ([3191549638723805190] ++ tail) = some tail from by
      intro tail
      rfl) suffix9764
  | decide +kernel

theorem ok_root_3_9_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.l.v).add T4_9.r.v).add T5_0.r.v) T1_5.r T2_2.r T3_3.l T4_9.r T5_0.r suffix9438 = some suffix9764 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.r T2_2.r T3_3.l T4_9.r T5_0.r suffix9439 = some suffix9764
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9694)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9636)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9539)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9473)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9440)
            · exact ok_root_3_9_0_b27_b0
            · exact ok_root_3_9_0_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9506)
            · exact ok_root_3_9_0_b27_b2
            · exact ok_root_3_9_0_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9572)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9540)
            · exact ok_root_3_9_0_b27_b4
            · exact ok_root_3_9_0_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9603)
            · exact ok_root_3_9_0_b27_b6
            · exact ok_root_3_9_0_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9664)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9638)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9637)
            · exact ok_root_3_9_0_b27_b8
            · exact ok_root_3_9_0_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9639)
            · exact ok_root_3_9_0_b27_b10
            · exact ok_root_3_9_0_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9666)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9665)
            · exact ok_root_3_9_0_b27_b12
            · exact ok_root_3_9_0_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9667)
            · exact ok_root_3_9_0_b27_b14
            · exact ok_root_3_9_0_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9758)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9723)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9696)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9695)
            · exact ok_root_3_9_0_b27_b16
            · exact ok_root_3_9_0_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9697)
            · exact ok_root_3_9_0_b27_b18
            · exact ok_root_3_9_0_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9725)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9724)
            · exact ok_root_3_9_0_b27_b20
            · exact ok_root_3_9_0_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9726)
            · exact ok_root_3_9_0_b27_b22
            · exact ok_root_3_9_0_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9761)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9759)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9758)
            · exact ok_root_3_9_0_b27_b24
            · exact ok_root_3_9_0_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9760)
            · exact ok_root_3_9_0_b27_b26
            · exact ok_root_3_9_0_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9762)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9761)
            · exact ok_root_3_9_0_b27_b28
            · exact ok_root_3_9_0_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9763)
            · exact ok_root_3_9_0_b27_b30
            · exact ok_root_3_9_0_b27_b31

theorem ok_root_3_9_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.r.v).add T4_9.l.v).add T5_0.l.v) T1_5.r T2_2.r T3_3.r T4_9.l T5_0.l suffix9764 = some suffix9764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.r.v).add T4_9.l.v).add T5_0.l.v) T1_5.r T2_2.r T3_3.r T4_9.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9764
  | decide +kernel

theorem ok_root_3_9_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.r.v).add T4_9.l.v).add T5_0.r.v) T1_5.r T2_2.r T3_3.r T4_9.l T5_0.r suffix9764 = some suffix9765 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.r.v).add T4_9.l.v).add T5_0.r.v) T1_5.r T2_2.r T3_3.r T4_9.l T5_0.r ([2470948598136070150] ++ tail) = some tail from by
      intro tail
      rfl) suffix9765
  | decide +kernel

theorem ok_root_3_9_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.r.v).add T4_9.r.v).add T5_0.l.v) T1_5.r T2_2.r T3_3.r T4_9.r T5_0.l suffix9765 = some suffix9766 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.r.v).add T4_9.r.v).add T5_0.l.v) T1_5.r T2_2.r T3_3.r T4_9.r T5_0.l ([3707734923021271046] ++ tail) = some tail from by
      intro tail
      rfl) suffix9766
  | decide +kernel

theorem ok_root_3_9_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.r.v).add T4_9.r.v).add T5_0.r.v) T1_5.r T2_2.r T3_3.r T4_9.r T5_0.r suffix9766 = some suffix9814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.r.v).add T4_9.r.v).add T5_0.r.v) T1_5.r T2_2.r T3_3.r T4_9.r T5_0.r ([0, 1, 2516054508206202886, 3434014346398449670, 0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 1, 1, 2758703993913368582, 1, 3699902053358915590, 3254266228061937670, 1, 1, 1, 2804056177567260678, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix9814
  | decide +kernel

theorem ok_root_3_9_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_2.v).add T3_3.v).add T4_9.v).add T5_0.v) T1_5 T2_2 T3_3 T4_9 T5_0 suffix5493 = some suffix9814 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_2 T3_3 T4_9 T5_0 suffix5494 = some suffix9814
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8520)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7698)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7497)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6065)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5611)
            · exact ok_root_3_9_0_b0
            · exact ok_root_3_9_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6457)
            · exact ok_root_3_9_0_b2
            · exact ok_root_3_9_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7506)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7498)
            · exact ok_root_3_9_0_b4
            · exact ok_root_3_9_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7511)
            · exact ok_root_3_9_0_b6
            · exact ok_root_3_9_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8435)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7855)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7701)
            · exact ok_root_3_9_0_b8
            · exact ok_root_3_9_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7863)
            · exact ok_root_3_9_0_b10
            · exact ok_root_3_9_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8439)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8435)
            · exact ok_root_3_9_0_b12
            · exact ok_root_3_9_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8440)
            · exact ok_root_3_9_0_b14
            · exact ok_root_3_9_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9429)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9299)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8533)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8524)
            · exact ok_root_3_9_0_b16
            · exact ok_root_3_9_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8675)
            · exact ok_root_3_9_0_b18
            · exact ok_root_3_9_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9301)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9299)
            · exact ok_root_3_9_0_b20
            · exact ok_root_3_9_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9307)
            · exact ok_root_3_9_0_b22
            · exact ok_root_3_9_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9764)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9437)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9430)
            · exact ok_root_3_9_0_b24
            · exact ok_root_3_9_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9438)
            · exact ok_root_3_9_0_b26
            · exact ok_root_3_9_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9765)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9764)
            · exact ok_root_3_9_0_b28
            · exact ok_root_3_9_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9766)
            · exact ok_root_3_9_0_b30
            · exact ok_root_3_9_0_b31

theorem ok_root_3_9_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.l.v).add T4_9.l.v).add T5_1.l.v) T1_5.l T2_2.l T3_3.l T4_9.l T5_1.l suffix9815 = some suffix9832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.l.v).add T4_9.l.v).add T5_1.l.v) T1_5.l T2_2.l T3_3.l T4_9.l T5_1.l ([0, 7805757552035922, 21, 8407847534675306, 8346274225293062, 7924504371841210, 21, 8056643319440770, 21, 8390732827125010, 8320535806501790, 225178670222639382, 45035075835314678, 8452304975234482, 315110169935691782, 107953872720240646, 8417292351800394] ++ tail) = some tail from by
      intro tail
      rfl) suffix9832
  | decide +kernel

theorem ok_root_3_9_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.l.v).add T4_9.l.v).add T5_1.r.v) T1_5.l T2_2.l T3_3.l T4_9.l T5_1.r suffix9832 = some suffix9832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.l.v).add T4_9.l.v).add T5_1.r.v) T1_5.l T2_2.l T3_3.l T4_9.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9832
  | decide +kernel

theorem ok_root_3_9_1_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_9.r.l T5_1.l.l suffix9833 = some suffix9834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_9.r.l T5_1.l.l ([7331300676651746] ++ tail) = some tail from by
      intro tail
      rfl) suffix9834
  | decide +kernel

theorem ok_root_3_9_1_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_9.r.l T5_1.l.r suffix9834 = some suffix9834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_9.r.l T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9834
  | decide +kernel

theorem ok_root_3_9_1_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_9.r.r T5_1.l.l suffix9834 = some suffix9835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_9.r.r T5_1.l.l ([636991063534374262] ++ tail) = some tail from by
      intro tail
      rfl) suffix9835
  | decide +kernel

theorem ok_root_3_9_1_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_9.r.r T5_1.l.r suffix9835 = some suffix9835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.l T2_2.l.l T3_3.l.l T4_9.r.r T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9835
  | decide +kernel

theorem ok_root_3_9_1_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_9.r.l T5_1.l.l suffix9835 = some suffix9836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_9.r.l T5_1.l.l ([7190734970562938] ++ tail) = some tail from by
      intro tail
      rfl) suffix9836
  | decide +kernel

theorem ok_root_3_9_1_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_9.r.l T5_1.l.r suffix9836 = some suffix9836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_9.r.l T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9836
  | decide +kernel

theorem ok_root_3_9_1_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_9.r.r T5_1.l.l suffix9836 = some suffix9837 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_9.r.r T5_1.l.l ([771905538359757794] ++ tail) = some tail from by
      intro tail
      rfl) suffix9837
  | decide +kernel

theorem ok_root_3_9_1_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_9.r.r T5_1.l.r suffix9837 = some suffix9837 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.l T2_2.l.l T3_3.l.r T4_9.r.r T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9837
  | decide +kernel

theorem ok_root_3_9_1_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_9.r.l T5_1.l.l suffix9837 = some suffix9870 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_9.r.l T5_1.l.l ([0, 123, 43166823932197958, 510890273708117558, 367021376471608726, 123, 61137241985051634, 123, 384982998439832894, 123, 1019, 123, 1019, 123, 1019, 123, 510951846170742254, 123, 1019, 123, 1019, 123, 123, 123, 123, 123, 1019, 123, 1019, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix9870
  | decide +kernel

theorem ok_root_3_9_1_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_9.r.l T5_1.l.r suffix9870 = some suffix9871 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_9.r.l T5_1.l.r ([7639077479770858] ++ tail) = some tail from by
      intro tail
      rfl) suffix9871
  | decide +kernel

theorem ok_root_3_9_1_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_9.r.r T5_1.l.l suffix9871 = some suffix9904 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_9.r.r T5_1.l.l ([0, 915686474166636494, 690867132922212054, 1415264700372373502, 1014739277664481262, 942646499321753438, 708828754898824838, 1406143229192654846, 1032683307455041454, 1019, 852803204916105190, 1802468362687524862, 1352394616704978942, 123, 879763230087982958, 1784330913339903998, 1334274750953467902, 744989493518392862, 556119784371895670, 243, 888955147870240454, 123, 583079809493466398, 1172198139006021470, 906899177652424318, 123, 1019, 243, 1059872030835609566, 123, 123, 123, 1095821663067811694] ++ tail) = some tail from by
      intro tail
      rfl) suffix9904
  | decide +kernel

theorem ok_root_3_9_1_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_9.r.r T5_1.l.r suffix9904 = some suffix9905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.l T2_2.l.r T3_3.l.l T4_9.r.r T5_1.l.r ([430362041683144046] ++ tail) = some tail from by
      intro tail
      rfl) suffix9905
  | decide +kernel

theorem ok_root_3_9_1_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_9.r.l T5_1.l.l suffix9905 = some suffix9936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_9.r.l T5_1.l.l ([0, 123, 21, 123, 384956610186030310, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix9936
  | decide +kernel

theorem ok_root_3_9_1_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_9.r.l T5_1.l.r suffix9936 = some suffix9937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_9.r.l T5_1.l.r ([7524891487906210] ++ tail) = some tail from by
      intro tail
      rfl) suffix9937
  | decide +kernel

theorem ok_root_3_9_1_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_9.r.r T5_1.l.l suffix9937 = some suffix9968 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_9.r.r T5_1.l.l ([0, 123, 717791973713710646, 1388014575929683966, 13, 123, 1351880328831791102, 123, 888726448928026374, 1775200663238643710, 1298144893328920574, 123, 897707259962502798, 1748073615395491838, 1262028229835526142, 123, 123, 123, 924852003527634478, 123, 123, 123, 13, 123, 123, 123, 123, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix9968
  | decide +kernel

theorem ok_root_3_9_1_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_9.r.r T5_1.l.r suffix9968 = some suffix9969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.l T2_2.l.r T3_3.l.r T4_9.r.r T5_1.l.r ([574274919745653738] ++ tail) = some tail from by
      intro tail
      rfl) suffix9969
  | decide +kernel

theorem ok_root_3_9_1_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_9.r.l T5_1.l.l suffix9969 = some suffix9970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_9.r.l T5_1.l.l ([7969061275735970] ++ tail) = some tail from by
      intro tail
      rfl) suffix9970
  | decide +kernel

theorem ok_root_3_9_1_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_9.r.l T5_1.l.r suffix9970 = some suffix9971 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_9.r.l T5_1.l.r ([7898529079621898] ++ tail) = some tail from by
      intro tail
      rfl) suffix9971
  | decide +kernel

theorem ok_root_3_9_1_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_9.r.r T5_1.l.l suffix9971 = some suffix9972 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_9.r.r T5_1.l.l ([673574015302187754] ++ tail) = some tail from by
      intro tail
      rfl) suffix9972
  | decide +kernel

theorem ok_root_3_9_1_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_9.r.r T5_1.l.r suffix9972 = some suffix9973 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.r T2_2.l.l T3_3.l.l T4_9.r.r T5_1.l.r ([268628280813550434] ++ tail) = some tail from by
      intro tail
      rfl) suffix9973
  | decide +kernel

theorem ok_root_3_9_1_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.r T2_2.l.l T3_3.l.r T4_9.r.l T5_1.l.l suffix9973 = some suffix9974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.r T2_2.l.l T3_3.l.r T4_9.r.l T5_1.l.l ([25838521760601538] ++ tail) = some tail from by
      intro tail
      rfl) suffix9974
  | decide +kernel

theorem ok_root_3_9_1_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.r T2_2.l.l T3_3.l.r T4_9.r.l T5_1.l.r suffix9974 = some suffix9974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.r T2_2.l.l T3_3.l.r T4_9.r.l T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9974
  | decide +kernel

theorem ok_root_3_9_1_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.r T2_2.l.l T3_3.l.r T4_9.r.r T5_1.l.l suffix9974 = some suffix9975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.r T2_2.l.l T3_3.l.r T4_9.r.r T5_1.l.l ([817451708833478946] ++ tail) = some tail from by
      intro tail
      rfl) suffix9975
  | decide +kernel

theorem ok_root_3_9_1_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.r T2_2.l.l T3_3.l.r T4_9.r.r T5_1.l.r suffix9975 = some suffix9976 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.r T2_2.l.l T3_3.l.r T4_9.r.r T5_1.l.r ([349508356119681546] ++ tail) = some tail from by
      intro tail
      rfl) suffix9976
  | decide +kernel

theorem ok_root_3_9_1_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.r T2_2.l.r T3_3.l.l T4_9.r.l T5_1.l.l suffix9976 = some suffix10009 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.r T2_2.l.r T3_3.l.l T4_9.r.l T5_1.l.l ([0, 123, 1019, 123, 1019, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 1019, 123, 1019, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix10009
  | decide +kernel

theorem ok_root_3_9_1_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.r T2_2.l.r T3_3.l.l T4_9.r.l T5_1.l.r suffix10009 = some suffix10010 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.r T2_2.l.r T3_3.l.l T4_9.r.l T5_1.l.r ([8197655978014690] ++ tail) = some tail from by
      intro tail
      rfl) suffix10010
  | decide +kernel

theorem ok_root_3_9_1_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.r T2_2.l.r T3_3.l.l T4_9.r.r T5_1.l.l suffix10010 = some suffix10043 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.r T2_2.l.r T3_3.l.l T4_9.r.r T5_1.l.l ([0, 123, 412435605390662586, 243, 745218192288939342, 123, 123, 123, 781176620563848446, 123, 1019, 243, 243, 123, 123, 123, 123, 123, 259814595982711194, 243, 243, 123, 123, 123, 646499640845744946, 123, 1019, 243, 243, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix10043
  | decide +kernel

theorem ok_root_3_9_1_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.r T2_2.l.r T3_3.l.l T4_9.r.r T5_1.l.r suffix10043 = some suffix10044 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.r T2_2.l.r T3_3.l.l T4_9.r.r T5_1.l.r ([439888211318897370] ++ tail) = some tail from by
      intro tail
      rfl) suffix10044
  | decide +kernel

theorem ok_root_3_9_1_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.r T2_2.l.r T3_3.l.r T4_9.r.l T5_1.l.l suffix10044 = some suffix10077 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.r T2_2.l.r T3_3.l.r T4_9.r.l T5_1.l.l ([0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix10077
  | decide +kernel

theorem ok_root_3_9_1_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.r T2_2.l.r T3_3.l.r T4_9.r.l T5_1.l.r suffix10077 = some suffix10078 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.r T2_2.l.r T3_3.l.r T4_9.r.l T5_1.l.r ([8101096506844714] ++ tail) = some tail from by
      intro tail
      rfl) suffix10078
  | decide +kernel

theorem ok_root_3_9_1_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.r T2_2.l.r T3_3.l.r T4_9.r.r T5_1.l.l suffix10078 = some suffix10111 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.r T2_2.l.r T3_3.l.r T4_9.r.r T5_1.l.l ([0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix10111
  | decide +kernel

theorem ok_root_3_9_1_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.r T2_2.l.r T3_3.l.r T4_9.r.r T5_1.l.r suffix10111 = some suffix10112 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.r T2_2.l.r T3_3.l.r T4_9.r.r T5_1.l.r ([601780303443437850] ++ tail) = some tail from by
      intro tail
      rfl) suffix10112
  | decide +kernel

theorem ok_root_3_9_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.l.v).add T4_9.r.v).add T5_1.l.v) T1_5.l T2_2.l T3_3.l T4_9.r T5_1.l suffix9832 = some suffix10112 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_2.l T3_3.l T4_9.r T5_1.l suffix9833 = some suffix10112
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9969)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9837)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9835)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9834)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9834)
            · exact ok_root_3_9_1_b2_b0
            · exact ok_root_3_9_1_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9835)
            · exact ok_root_3_9_1_b2_b2
            · exact ok_root_3_9_1_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9836)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9836)
            · exact ok_root_3_9_1_b2_b4
            · exact ok_root_3_9_1_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9837)
            · exact ok_root_3_9_1_b2_b6
            · exact ok_root_3_9_1_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9905)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9871)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9870)
            · exact ok_root_3_9_1_b2_b8
            · exact ok_root_3_9_1_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9904)
            · exact ok_root_3_9_1_b2_b10
            · exact ok_root_3_9_1_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9937)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9936)
            · exact ok_root_3_9_1_b2_b12
            · exact ok_root_3_9_1_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9968)
            · exact ok_root_3_9_1_b2_b14
            · exact ok_root_3_9_1_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9976)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9973)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9971)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9970)
            · exact ok_root_3_9_1_b2_b16
            · exact ok_root_3_9_1_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9972)
            · exact ok_root_3_9_1_b2_b18
            · exact ok_root_3_9_1_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9974)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9974)
            · exact ok_root_3_9_1_b2_b20
            · exact ok_root_3_9_1_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9975)
            · exact ok_root_3_9_1_b2_b22
            · exact ok_root_3_9_1_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10044)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10010)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10009)
            · exact ok_root_3_9_1_b2_b24
            · exact ok_root_3_9_1_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10043)
            · exact ok_root_3_9_1_b2_b26
            · exact ok_root_3_9_1_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10078)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10077)
            · exact ok_root_3_9_1_b2_b28
            · exact ok_root_3_9_1_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10111)
            · exact ok_root_3_9_1_b2_b30
            · exact ok_root_3_9_1_b2_b31

theorem ok_root_3_9_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.l.v).add T4_9.r.v).add T5_1.r.v) T1_5.l T2_2.l T3_3.l T4_9.r T5_1.r suffix10112 = some suffix10113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.l.v).add T4_9.r.v).add T5_1.r.v) T1_5.l T2_2.l T3_3.l T4_9.r T5_1.r ([7951124100835874] ++ tail) = some tail from by
      intro tail
      rfl) suffix10113
  | decide +kernel

theorem ok_root_3_9_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.r.v).add T4_9.l.v).add T5_1.l.v) T1_5.l T2_2.l T3_3.r T4_9.l T5_1.l suffix10113 = some suffix10114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.r.v).add T4_9.l.v).add T5_1.l.v) T1_5.l T2_2.l T3_3.r T4_9.l T5_1.l ([8250312153202958] ++ tail) = some tail from by
      intro tail
      rfl) suffix10114
  | decide +kernel

theorem ok_root_3_9_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.r.v).add T4_9.l.v).add T5_1.r.v) T1_5.l T2_2.l T3_3.r T4_9.l T5_1.r suffix10114 = some suffix10114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.r.v).add T4_9.l.v).add T5_1.r.v) T1_5.l T2_2.l T3_3.r T4_9.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10114
  | decide +kernel

theorem ok_root_3_9_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.r.v).add T4_9.r.v).add T5_1.l.v) T1_5.l T2_2.l T3_3.r T4_9.r T5_1.l suffix10114 = some suffix10182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.r.v).add T4_9.r.v).add T5_1.l.v) T1_5.l T2_2.l T3_3.r T4_9.r T5_1.l ([0, 70170829729384450, 843866375425116794, 421521968788268714, 7463439112874066, 906503353678124942, 664223767091702418, 1244686741703985242, 187818574664377418, 916398959207204754, 0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 71054837312816290, 0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 718724360207648666, 719375271637319766, 1353283306965337186, 790720381619906114] ++ tail) = some tail from by
      intro tail
      rfl) suffix10182
  | decide +kernel

theorem ok_root_3_9_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.r.v).add T4_9.r.v).add T5_1.r.v) T1_5.l T2_2.l T3_3.r T4_9.r T5_1.r suffix10182 = some suffix10183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_3.r.v).add T4_9.r.v).add T5_1.r.v) T1_5.l T2_2.l T3_3.r T4_9.r T5_1.r ([7771113415476994] ++ tail) = some tail from by
      intro tail
      rfl) suffix10183
  | decide +kernel

theorem ok_root_3_9_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.l.v).add T4_9.l.v).add T5_1.l.v) T1_5.l T2_2.r T3_3.l T4_9.l T5_1.l suffix10183 = some suffix10206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.l.v).add T4_9.l.v).add T5_1.l.v) T1_5.l T2_2.r T3_3.l T4_9.l T5_1.l ([0, 54041642699342638, 8847711024358690, 8241171698706410, 8997378529886478, 8733984585552486, 8188670027064922, 900717710717366798, 990789865270317966, 8848092416698010, 1044701918317768814, 8795848459850770, 981694870804905990, 936747032753070150, 27020822608413502, 1192986113156268038, 1228971135667232774, 9006784826130710, 1697502821599715334, 1814684363857575942, 801639429690638774, 1949326640793092102, 945570247713898502] ++ tail) = some tail from by
      intro tail
      rfl) suffix10206
  | decide +kernel

theorem ok_root_3_9_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.l.v).add T4_9.l.v).add T5_1.r.v) T1_5.l T2_2.r T3_3.l T4_9.l T5_1.r suffix10206 = some suffix10207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.l.v).add T4_9.l.v).add T5_1.r.v) T1_5.l T2_2.r T3_3.l T4_9.l T5_1.r ([8742720544506854] ++ tail) = some tail from by
      intro tail
      rfl) suffix10207
  | decide +kernel

theorem ok_root_3_9_1_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.l T2_2.r.l T3_3.l.l T4_9.r.l T5_1.l.l suffix10208 = some suffix10241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.l T2_2.r.l T3_3.l.l T4_9.r.l T5_1.l.l ([0, 123, 1019, 1019, 1019, 123, 1019, 123, 1019, 1019, 1019, 1019, 1019, 123, 1019, 123, 1019, 123, 1019, 123, 1019, 123, 123, 123, 123, 123, 1019, 123, 1019, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix10241
  | decide +kernel

theorem ok_root_3_9_1_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.l T2_2.r.l T3_3.l.l T4_9.r.l T5_1.l.r suffix10241 = some suffix10242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.l T2_2.r.l T3_3.l.l T4_9.r.l T5_1.l.r ([7925069701573346] ++ tail) = some tail from by
      intro tail
      rfl) suffix10242
  | decide +kernel

theorem ok_root_3_9_1_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.l T2_2.r.l T3_3.l.l T4_9.r.r T5_1.l.l suffix10242 = some suffix10271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.l T2_2.r.l T3_3.l.l T4_9.r.r T5_1.l.l ([0, 1019, 1019, 9, 9, 123, 1019, 2189645619669610358, 9, 1019, 1019, 1019, 9, 123, 1019, 243, 1019, 123, 123, 123, 1019, 1019, 1019, 1019, 1019, 123, 123, 123, 1019] ++ tail) = some tail from by
      intro tail
      rfl) suffix10271
  | decide +kernel

theorem ok_root_3_9_1_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.l T2_2.r.l T3_3.l.l T4_9.r.r T5_1.l.r suffix10271 = some suffix10272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.l T2_2.r.l T3_3.l.l T4_9.r.r T5_1.l.r ([1051858342862998718] ++ tail) = some tail from by
      intro tail
      rfl) suffix10272
  | decide +kernel

theorem ok_root_3_9_1_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.l T2_2.r.l T3_3.l.r T4_9.r.l T5_1.l.l suffix10272 = some suffix10305 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.l T2_2.r.l T3_3.l.r T4_9.r.l T5_1.l.l ([0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 1019, 123, 1199650315002236470, 123, 511171747784223782, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix10305
  | decide +kernel

theorem ok_root_3_9_1_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.l T2_2.r.l T3_3.l.r T4_9.r.l T5_1.l.r suffix10305 = some suffix10306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.l T2_2.r.l T3_3.l.r T4_9.r.l T5_1.l.r ([133828153484609778] ++ tail) = some tail from by
      intro tail
      rfl) suffix10306
  | decide +kernel

theorem ok_root_3_9_1_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.l T2_2.r.l T3_3.l.r T4_9.r.r T5_1.l.l suffix10306 = some suffix10339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.l T2_2.r.l T3_3.l.r T4_9.r.r T5_1.l.l ([0, 123, 1163217232711348190, 2189548939955826518, 9, 123, 123, 123, 1658274267263012798, 123, 9, 9, 9, 123, 1694632634302738030, 9, 9, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix10339
  | decide +kernel

theorem ok_root_3_9_1_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.l T2_2.r.l T3_3.l.r T4_9.r.r T5_1.l.r suffix10339 = some suffix10340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.l T2_2.r.l T3_3.l.r T4_9.r.r T5_1.l.r ([1006629150370597786] ++ tail) = some tail from by
      intro tail
      rfl) suffix10340
  | decide +kernel

theorem ok_root_3_9_1_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.l T2_2.r.r T3_3.l.l T4_9.r.l T5_1.l.l suffix10340 = some suffix10341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.l T2_2.r.r T3_3.l.l T4_9.r.l T5_1.l.l ([1894566553093232714] ++ tail) = some tail from by
      intro tail
      rfl) suffix10341
  | decide +kernel

theorem ok_root_3_9_1_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.l T2_2.r.r T3_3.l.l T4_9.r.l T5_1.l.r suffix10341 = some suffix10342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.l T2_2.r.r T3_3.l.l T4_9.r.l T5_1.l.r ([1079591848637090210] ++ tail) = some tail from by
      intro tail
      rfl) suffix10342
  | decide +kernel

theorem ok_root_3_9_1_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.l T2_2.r.r T3_3.l.l T4_9.r.r T5_1.l.l suffix10342 = some suffix10343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.l T2_2.r.r T3_3.l.l T4_9.r.r T5_1.l.l ([2416157371613014682] ++ tail) = some tail from by
      intro tail
      rfl) suffix10343
  | decide +kernel

theorem ok_root_3_9_1_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.l T2_2.r.r T3_3.l.l T4_9.r.r T5_1.l.r suffix10343 = some suffix10344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.l T2_2.r.r T3_3.l.l T4_9.r.r T5_1.l.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix10344
  | decide +kernel

theorem ok_root_3_9_1_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.l T2_2.r.r T3_3.l.r T4_9.r.l T5_1.l.l suffix10344 = some suffix10345 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.l T2_2.r.r T3_3.l.r T4_9.r.l T5_1.l.l ([1894443948956948010] ++ tail) = some tail from by
      intro tail
      rfl) suffix10345
  | decide +kernel

theorem ok_root_3_9_1_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.l T2_2.r.r T3_3.l.r T4_9.r.l T5_1.l.r suffix10345 = some suffix10346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.l T2_2.r.r T3_3.l.r T4_9.r.l T5_1.l.r ([1043484299097950186] ++ tail) = some tail from by
      intro tail
      rfl) suffix10346
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
