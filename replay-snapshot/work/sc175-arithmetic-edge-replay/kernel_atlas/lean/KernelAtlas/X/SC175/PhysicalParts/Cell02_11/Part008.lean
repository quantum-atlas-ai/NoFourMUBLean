import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_11.Part007

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_5_1_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.r T3_4.l.r T4_5.r.l T5_1.l.r suffix10375 = some suffix10408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.r T3_4.l.r T4_5.r.l T5_1.l.r ([0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 1075, 1075, 1075, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 1075, 1075, 1075, 419, 419, 419, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix10408
  | decide +kernel

theorem ok_root_4_5_1_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.r T3_4.l.r T4_5.r.r T5_1.l.l suffix10408 = some suffix10441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.r T3_4.l.r T4_5.r.r T5_1.l.l ([0, 607, 379, 379, 379, 419, 379, 379, 379, 1075, 1075, 1075, 1075, 607, 607, 607, 607, 1075, 1075, 379, 379, 419, 419, 379, 379, 1075, 1075, 1075, 1075, 1075, 419, 1075, 1075] ++ tail) = some tail from by
      intro tail
      rfl) suffix10441
  | decide +kernel

theorem ok_root_4_5_1_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.r T3_4.l.r T4_5.r.r T5_1.l.r suffix10441 = some suffix10474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.r T3_4.l.r T4_5.r.r T5_1.l.r ([0, 379, 1075, 379, 379, 379, 419, 379, 379, 1075, 1075, 1075, 1075, 419, 1075, 379, 1075, 1075, 1075, 379, 379, 419, 419, 379, 379, 1075, 1075, 1075, 1075, 419, 419, 1075, 1075] ++ tail) = some tail from by
      intro tail
      rfl) suffix10474
  | decide +kernel

theorem ok_root_4_5_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_1.l.v) T1_2.r T2_11.r T3_4.l T4_5.r T5_1.l suffix9548 = some suffix10474 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_11.r T3_4.l T4_5.r T5_1.l suffix9549 = some suffix10474
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10009)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9810)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9678)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9612)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9582)
            · exact ok_root_4_5_1_b26_b0
            · exact ok_root_4_5_1_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9645)
            · exact ok_root_4_5_1_b26_b2
            · exact ok_root_4_5_1_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9744)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9711)
            · exact ok_root_4_5_1_b26_b4
            · exact ok_root_4_5_1_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9777)
            · exact ok_root_4_5_1_b26_b6
            · exact ok_root_4_5_1_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9888)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9835)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9827)
            · exact ok_root_4_5_1_b26_b8
            · exact ok_root_4_5_1_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9861)
            · exact ok_root_4_5_1_b26_b10
            · exact ok_root_4_5_1_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9943)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9917)
            · exact ok_root_4_5_1_b26_b12
            · exact ok_root_4_5_1_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9976)
            · exact ok_root_4_5_1_b26_b14
            · exact ok_root_4_5_1_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10273)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10141)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10075)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10042)
            · exact ok_root_4_5_1_b26_b16
            · exact ok_root_4_5_1_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10108)
            · exact ok_root_4_5_1_b26_b18
            · exact ok_root_4_5_1_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10174)
            · exact ok_root_4_5_1_b26_b20
            · exact ok_root_4_5_1_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10240)
            · exact ok_root_4_5_1_b26_b22
            · exact ok_root_4_5_1_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10342)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10313)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10294)
            · exact ok_root_4_5_1_b26_b24
            · exact ok_root_4_5_1_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10314)
            · exact ok_root_4_5_1_b26_b26
            · exact ok_root_4_5_1_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10408)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10375)
            · exact ok_root_4_5_1_b26_b28
            · exact ok_root_4_5_1_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10441)
            · exact ok_root_4_5_1_b26_b30
            · exact ok_root_4_5_1_b26_b31

theorem ok_root_4_5_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_1.r.v) T1_2.r T2_11.r T3_4.l T4_5.r T5_1.r suffix10474 = some suffix10707 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_1.r.v) T1_2.r T2_11.r T3_4.l T4_5.r T5_1.r ([0, 2590663736181247998, 2396227259432406854, 0, 1075, 9, 1075, 1075, 1075, 1075, 419, 419, 1075, 1075, 419, 419, 0, 1075, 379, 4356568016410908418, 379, 1075, 379, 1075, 379, 379, 379, 379, 379, 1075, 1075, 379, 1075, 1075, 1075, 379, 1075, 4374006356399626730, 0, 1075, 0, 1075, 1075, 1075, 1075, 1075, 1075, 0, 1075, 1075, 419, 1075, 1075, 0, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 379, 1075, 1075, 1075, 1075, 1075, 1075, 9, 1947049641606955006, 0, 1075, 1075, 379, 1075, 1075, 1075, 1075, 379, 1075, 1075, 379, 1075, 1075, 1075, 1075, 1075, 1075, 3341678468659362902, 0, 419, 1075, 3806209082948327898, 419, 419, 4167698186862859978, 419, 1075, 1075, 419, 419, 1075, 419, 1075, 3761331446346684818, 419, 419, 4086677365504087738, 419, 1075, 1075, 419, 419, 419, 1075, 3798508329823639882, 0, 379, 1075, 379, 1075, 379, 4185624710383408786, 379, 379, 1075, 1075, 379, 1075, 419, 1075, 379, 1075, 1075, 1075, 379, 1075, 419, 4113646281207846514, 379, 4140632789089261090, 1075, 1075, 379, 1075, 419, 1075, 379, 1075, 3861286509546051706, 0, 1075, 1075, 1075, 1075, 0, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1573013849896054782, 0, 1075, 1075, 1075, 419, 419, 1075, 1075, 1075, 1075, 1075, 1075, 419, 419, 1075, 1075, 419, 419, 1075, 3326809138373687754, 0, 1075, 1075, 379, 1075, 1075, 1075, 379, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 419, 1075, 379, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 3074309024654522442] ++ tail) = some tail from by
      intro tail
      rfl) suffix10707
  | decide +kernel

theorem ok_root_4_5_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_1.l.v) T1_2.r T2_11.r T3_4.r T4_5.l T5_1.l suffix10707 = some suffix10826 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_1.l.v) T1_2.r T2_11.r T3_4.r T4_5.l T5_1.l ([0, 3274113222782781738, 0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 2895803264642114786, 9, 2049134003997620386, 2607264827666065394, 2967868843660929130, 3683898418784925674, 0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 2922833512755283394, 2724675455560361050, 3084788130677392530, 1661824229900824462, 0, 419, 419, 419, 419, 419, 419, 419, 419, 2193250209972020642, 2544417284188251530] ++ tail) = some tail from by
      intro tail
      rfl) suffix10826
  | decide +kernel

theorem ok_root_4_5_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_1.r.v) T1_2.r T2_11.r T3_4.r T4_5.l T5_1.r suffix10826 = some suffix10829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_1.r.v) T1_2.r T2_11.r T3_4.r T4_5.l T5_1.r ([0, 3737414836574369418, 2778323333431510810] ++ tail) = some tail from by
      intro tail
      rfl) suffix10829
  | decide +kernel

theorem ok_root_4_5_1_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.l T3_4.r.l T4_5.r.l T5_1.l.l suffix10830 = some suffix10863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.l T3_4.r.l T4_5.r.l T5_1.l.l ([0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 379, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix10863
  | decide +kernel

theorem ok_root_4_5_1_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.l T3_4.r.l T4_5.r.l T5_1.l.r suffix10863 = some suffix10893 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.l T3_4.r.l T4_5.r.l T5_1.l.r ([0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix10893
  | decide +kernel

theorem ok_root_4_5_1_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.l T3_4.r.l T4_5.r.r T5_1.l.l suffix10893 = some suffix10926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.l T3_4.r.l T4_5.r.r T5_1.l.l ([0, 379, 379, 379, 379, 607, 419, 379, 379, 379, 379, 379, 379, 607, 419, 607, 379, 291, 379, 291, 379, 419, 379, 291, 379, 379, 379, 379, 379, 419, 419, 379, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix10926
  | decide +kernel

theorem ok_root_4_5_1_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.l T3_4.r.l T4_5.r.r T5_1.l.r suffix10926 = some suffix10959 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.l T3_4.r.l T4_5.r.r T5_1.l.r ([0, 379, 379, 379, 379, 419, 9, 379, 379, 379, 607, 379, 379, 419, 607, 379, 607, 379, 379, 379, 379, 379, 419, 379, 379, 379, 379, 379, 379, 419, 419, 379, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix10959
  | decide +kernel

theorem ok_root_4_5_1_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.l T3_4.r.r T4_5.r.l T5_1.l.l suffix10959 = some suffix10960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.l T3_4.r.r T4_5.r.l T5_1.l.l ([2724675661442335542] ++ tail) = some tail from by
      intro tail
      rfl) suffix10960
  | decide +kernel

theorem ok_root_4_5_1_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.l T3_4.r.r T4_5.r.l T5_1.l.r suffix10960 = some suffix10961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.l T3_4.r.r T4_5.r.l T5_1.l.r ([2994505074847482914] ++ tail) = some tail from by
      intro tail
      rfl) suffix10961
  | decide +kernel

theorem ok_root_4_5_1_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.l T3_4.r.r T4_5.r.r T5_1.l.l suffix10961 = some suffix10962 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.l T3_4.r.r T4_5.r.r T5_1.l.l ([2562546461437821294] ++ tail) = some tail from by
      intro tail
      rfl) suffix10962
  | decide +kernel

theorem ok_root_4_5_1_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.l T3_4.r.r T4_5.r.r T5_1.l.r suffix10962 = some suffix10963 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.l T3_4.r.r T4_5.r.r T5_1.l.r ([2877455731289137830] ++ tail) = some tail from by
      intro tail
      rfl) suffix10963
  | decide +kernel

theorem ok_root_4_5_1_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.r T3_4.r.l T4_5.r.l T5_1.l.l suffix10963 = some suffix10989 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.r T3_4.r.l T4_5.r.l T5_1.l.l ([0, 419, 419, 419, 419, 419, 419, 419, 419, 607, 607, 607, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix10989
  | decide +kernel

theorem ok_root_4_5_1_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.r T3_4.r.l T4_5.r.l T5_1.l.r suffix10989 = some suffix11006 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.r T3_4.r.l T4_5.r.l T5_1.l.r ([0, 419, 419, 419, 419, 607, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix11006
  | decide +kernel

theorem ok_root_4_5_1_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.r T3_4.r.l T4_5.r.r T5_1.l.l suffix11006 = some suffix11039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.r T3_4.r.l T4_5.r.r T5_1.l.l ([0, 607, 607, 607, 379, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 419, 419, 379, 379, 419, 419, 607, 607, 607, 607, 607, 607, 607, 419, 607, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix11039
  | decide +kernel

theorem ok_root_4_5_1_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.r T3_4.r.l T4_5.r.r T5_1.l.r suffix11039 = some suffix11069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.r T3_4.r.l T4_5.r.r T5_1.l.r ([0, 607, 607, 379, 607, 607, 607, 607, 607, 1075, 607, 1075, 607, 607, 419, 419, 379, 379, 419, 419, 379, 607, 419, 1075, 607, 1075, 419, 419, 607, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix11069
  | decide +kernel

theorem ok_root_4_5_1_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.r T3_4.r.r T4_5.r.l T5_1.l.l suffix11069 = some suffix11070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.r T3_4.r.r T4_5.r.l T5_1.l.l ([2256300810645451954] ++ tail) = some tail from by
      intro tail
      rfl) suffix11070
  | decide +kernel

theorem ok_root_4_5_1_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.r T3_4.r.r T4_5.r.l T5_1.l.r suffix11070 = some suffix11071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.r T3_4.r.r T4_5.r.l T5_1.l.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix11071
  | decide +kernel

theorem ok_root_4_5_1_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.r T3_4.r.r T4_5.r.r T5_1.l.l suffix11071 = some suffix11072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.r T3_4.r.r T4_5.r.r T5_1.l.l ([2112186009125204774] ++ tail) = some tail from by
      intro tail
      rfl) suffix11072
  | decide +kernel

theorem ok_root_4_5_1_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.r T3_4.r.r T4_5.r.r T5_1.l.r suffix11072 = some suffix11073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.r T3_4.r.r T4_5.r.r T5_1.l.r ([2454160925875061718] ++ tail) = some tail from by
      intro tail
      rfl) suffix11073
  | decide +kernel

theorem ok_root_4_5_1_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.l T3_4.r.l T4_5.r.l T5_1.l.l suffix11073 = some suffix11106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.l T3_4.r.l T4_5.r.l T5_1.l.l ([0, 419, 419, 291, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 291, 419, 419, 419, 291, 419, 419, 419, 419, 419, 419, 419, 419, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix11106
  | decide +kernel

theorem ok_root_4_5_1_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.l T3_4.r.l T4_5.r.l T5_1.l.r suffix11106 = some suffix11139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.l T3_4.r.l T4_5.r.l T5_1.l.r ([0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix11139
  | decide +kernel

theorem ok_root_4_5_1_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.l T3_4.r.l T4_5.r.r T5_1.l.l suffix11139 = some suffix11172 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.l T3_4.r.l T4_5.r.r T5_1.l.l ([0, 291, 291, 291, 291, 291, 379, 291, 291, 379, 379, 379, 379, 419, 419, 379, 379, 291, 291, 291, 291, 291, 291, 291, 291, 419, 379, 291, 379, 419, 419, 291, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix11172
  | decide +kernel

theorem ok_root_4_5_1_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.l T3_4.r.l T4_5.r.r T5_1.l.r suffix11172 = some suffix11205 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.l T3_4.r.l T4_5.r.r T5_1.l.r ([0, 379, 379, 379, 379, 379, 419, 379, 379, 379, 379, 379, 379, 419, 419, 379, 379, 379, 379, 379, 379, 419, 419, 379, 379, 379, 379, 379, 379, 419, 419, 379, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix11205
  | decide +kernel

theorem ok_root_4_5_1_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.l T3_4.r.r T4_5.r.l T5_1.l.l suffix11205 = some suffix11206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.l T3_4.r.r T4_5.r.l T5_1.l.l ([2526517449913426614] ++ tail) = some tail from by
      intro tail
      rfl) suffix11206
  | decide +kernel

theorem ok_root_4_5_1_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.l T3_4.r.r T4_5.r.l T5_1.l.r suffix11206 = some suffix11207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.l T3_4.r.r T4_5.r.l T5_1.l.r ([2931692397914080030] ++ tail) = some tail from by
      intro tail
      rfl) suffix11207
  | decide +kernel

theorem ok_root_4_5_1_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.l T3_4.r.r T4_5.r.r T5_1.l.l suffix11207 = some suffix11208 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.l T3_4.r.r T4_5.r.r T5_1.l.l ([2355381033465938166] ++ tail) = some tail from by
      intro tail
      rfl) suffix11208
  | decide +kernel

theorem ok_root_4_5_1_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.l T3_4.r.r T4_5.r.r T5_1.l.r suffix11208 = some suffix11209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.l T3_4.r.r T4_5.r.r T5_1.l.r ([2787630269864460662] ++ tail) = some tail from by
      intro tail
      rfl) suffix11209
  | decide +kernel

theorem ok_root_4_5_1_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.r T3_4.r.l T4_5.r.l T5_1.l.l suffix11209 = some suffix11242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.r T3_4.r.l T4_5.r.l T5_1.l.l ([0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix11242
  | decide +kernel

theorem ok_root_4_5_1_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.r T3_4.r.l T4_5.r.l T5_1.l.r suffix11242 = some suffix11274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.r T3_4.r.l T4_5.r.l T5_1.l.r ([0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix11274
  | decide +kernel

theorem ok_root_4_5_1_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.r T3_4.r.l T4_5.r.r T5_1.l.l suffix11274 = some suffix11307 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.r T3_4.r.l T4_5.r.r T5_1.l.l ([0, 419, 419, 379, 379, 419, 419, 607, 379, 607, 419, 607, 607, 419, 419, 607, 607, 419, 419, 607, 379, 419, 419, 607, 419, 419, 419, 1075, 1075, 419, 419, 1134904280889529278, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix11307
  | decide +kernel

theorem ok_root_4_5_1_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.r T3_4.r.l T4_5.r.r T5_1.l.r suffix11307 = some suffix11340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.r T3_4.r.l T4_5.r.r T5_1.l.r ([0, 419, 419, 379, 379, 419, 419, 379, 379, 419, 419, 607, 1075, 419, 419, 419, 419, 419, 419, 379, 379, 419, 419, 379, 379, 419, 419, 419, 419, 419, 419, 419, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix11340
  | decide +kernel

theorem ok_root_4_5_1_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.r T3_4.r.r T4_5.r.l T5_1.l.l suffix11340 = some suffix11341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.r T3_4.r.r T4_5.r.l T5_1.l.l ([2022113793490916410] ++ tail) = some tail from by
      intro tail
      rfl) suffix11341
  | decide +kernel

theorem ok_root_4_5_1_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.r T3_4.r.r T4_5.r.l T5_1.l.r suffix11341 = some suffix11342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.r T3_4.r.r T4_5.r.l T5_1.l.r ([2409327145251415114] ++ tail) = some tail from by
      intro tail
      rfl) suffix11342
  | decide +kernel

theorem ok_root_4_5_1_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.r T3_4.r.r T4_5.r.r T5_1.l.l suffix11342 = some suffix11343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.r T3_4.r.r T4_5.r.r T5_1.l.l ([1868991784126001838] ++ tail) = some tail from by
      intro tail
      rfl) suffix11343
  | decide +kernel

theorem ok_root_4_5_1_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.r T3_4.r.r T4_5.r.r T5_1.l.r suffix11343 = some suffix11344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.r T3_4.r.r T4_5.r.r T5_1.l.r ([2274254615680492254] ++ tail) = some tail from by
      intro tail
      rfl) suffix11344
  | decide +kernel

theorem ok_root_4_5_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_1.l.v) T1_2.r T2_11.r T3_4.r T4_5.r T5_1.l suffix10829 = some suffix11344 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_11.r T3_4.r T4_5.r T5_1.l suffix10830 = some suffix11344
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11073)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10963)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10959)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10893)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10863)
            · exact ok_root_4_5_1_b30_b0
            · exact ok_root_4_5_1_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10926)
            · exact ok_root_4_5_1_b30_b2
            · exact ok_root_4_5_1_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10960)
            · exact ok_root_4_5_1_b30_b4
            · exact ok_root_4_5_1_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10962)
            · exact ok_root_4_5_1_b30_b6
            · exact ok_root_4_5_1_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11069)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11006)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10989)
            · exact ok_root_4_5_1_b30_b8
            · exact ok_root_4_5_1_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11039)
            · exact ok_root_4_5_1_b30_b10
            · exact ok_root_4_5_1_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11071)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11070)
            · exact ok_root_4_5_1_b30_b12
            · exact ok_root_4_5_1_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11072)
            · exact ok_root_4_5_1_b30_b14
            · exact ok_root_4_5_1_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11209)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11205)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11106)
            · exact ok_root_4_5_1_b30_b16
            · exact ok_root_4_5_1_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11172)
            · exact ok_root_4_5_1_b30_b18
            · exact ok_root_4_5_1_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11206)
            · exact ok_root_4_5_1_b30_b20
            · exact ok_root_4_5_1_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11208)
            · exact ok_root_4_5_1_b30_b22
            · exact ok_root_4_5_1_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11340)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11274)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11242)
            · exact ok_root_4_5_1_b30_b24
            · exact ok_root_4_5_1_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11307)
            · exact ok_root_4_5_1_b30_b26
            · exact ok_root_4_5_1_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11341)
            · exact ok_root_4_5_1_b30_b28
            · exact ok_root_4_5_1_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11343)
            · exact ok_root_4_5_1_b30_b30
            · exact ok_root_4_5_1_b30_b31

theorem ok_root_4_5_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_1.r.v) T1_2.r T2_11.r T3_4.r T4_5.r T5_1.r suffix11344 = some suffix11476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_1.r.v) T1_2.r T2_11.r T3_4.r T4_5.r T5_1.r ([0, 3565908537518646802, 0, 9, 379, 9, 9, 4520743139661001198, 379, 419, 379, 419, 9, 379, 9, 419, 9, 9, 9, 0, 9, 1075, 1075, 1075, 9, 1075, 1075, 9, 0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 3809191458146743690, 0, 419, 4592514929713640046, 379, 4511370971692921398, 419, 379, 419, 9, 379, 1075, 419, 419, 379, 9, 419, 4529411758531646078, 379, 4439295785594745398, 419, 419, 379, 4097835585678250158, 419, 419, 379, 1075, 419, 419, 379, 3539538284430008662, 3710077331080860706, 3165589582345094142, 3066563351784882846, 0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 9, 0, 419, 1075, 379, 1075, 419, 419, 9, 419, 1075, 1075, 419, 1075, 419, 419, 379, 1075, 419, 419, 419, 419, 419, 1075, 1075, 1075, 419, 419, 1075, 2796056952749081874, 9, 2580209342609810366] ++ tail) = some tail from by
      intro tail
      rfl) suffix11476
  | decide +kernel

theorem ok_root_4_5_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_11.v).add T3_4.v).add T4_5.v).add T5_1.v) T1_2 T2_11 T3_4 T4_5 T5_1 suffix6757 = some suffix11476 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_11 T3_4 T4_5 T5_1 suffix6758 = some suffix11476
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7836)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7331)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7185)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6858)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6857)
            · exact ok_root_4_5_1_b0
            · exact ok_root_4_5_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7184)
            · exact ok_root_4_5_1_b2
            · exact ok_root_4_5_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7200)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7200)
            · exact ok_root_4_5_1_b4
            · exact ok_root_4_5_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7330)
            · exact ok_root_4_5_1_b6
            · exact ok_root_4_5_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7695)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7367)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7366)
            · exact ok_root_4_5_1_b8
            · exact ok_root_4_5_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7688)
            · exact ok_root_4_5_1_b10
            · exact ok_root_4_5_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7704)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7704)
            · exact ok_root_4_5_1_b12
            · exact ok_root_4_5_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7833)
            · exact ok_root_4_5_1_b14
            · exact ok_root_4_5_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9305)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8760)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8151)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8146)
            · exact ok_root_4_5_1_b16
            · exact ok_root_4_5_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8751)
            · exact ok_root_4_5_1_b18
            · exact ok_root_4_5_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8897)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8896)
            · exact ok_root_4_5_1_b20
            · exact ok_root_4_5_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9298)
            · exact ok_root_4_5_1_b22
            · exact ok_root_4_5_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10707)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9548)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9542)
            · exact ok_root_4_5_1_b24
            · exact ok_root_4_5_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10474)
            · exact ok_root_4_5_1_b26
            · exact ok_root_4_5_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10829)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10826)
            · exact ok_root_4_5_1_b28
            · exact ok_root_4_5_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11344)
            · exact ok_root_4_5_1_b30
            · exact ok_root_4_5_1_b31

theorem ok_root_4_5_2 : run_root_4_5 T5_2 suffix11476 = some suffix11479 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_5 T5_2 ([0, 3226472508996336870, 2759408022581938226] ++ tail) = some tail from by
      intro tail
      rfl) suffix11479
  | decide +kernel

theorem ok_root_4_5_3 : run_root_4_5 T5_3 suffix11479 = some suffix11479 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_5 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11479
  | decide +kernel

theorem ok_root_4_5_4 : run_root_4_5 T5_4 suffix11479 = some suffix11479 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_5 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11479
  | decide +kernel

theorem ok_root_4_5_5 : run_root_4_5 T5_5 suffix11479 = some suffix11479 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_5 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11479
  | decide +kernel

theorem ok_root_4_5_6 : run_root_4_5 T5_6 suffix11479 = some suffix11479 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_5 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11479
  | decide +kernel

theorem ok_root_4_5_7 : run_root_4_5 T5_7 suffix11479 = some suffix11479 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_5 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11479
  | decide +kernel

theorem ok_root_4_5_8 : run_root_4_5 T5_8 suffix11479 = some suffix11479 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_5 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11479
  | decide +kernel

theorem ok_root_4_5_9 : run_root_4_5 T5_9 suffix11479 = some suffix11479 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_5 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11479
  | decide +kernel

theorem ok_root_4_5_10 : run_root_4_5 T5_10 suffix11479 = some suffix11479 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_5 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11479
  | decide +kernel

theorem ok_root_4_5_11 : run_root_4_5 T5_11 suffix11479 = some suffix11481 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_5 T5_11 ([0, 2425241183256554010] ++ tail) = some tail from by
      intro tail
      rfl) suffix11481
  | decide +kernel

theorem ok_root_4_5 : run_root_4 T4_5 suffix795 = some suffix11481 := by
  have h12 : allH [] run_root_4_5 suffix11481 = some suffix11481 := rfl
  have h11 := prepend (f := run_root_4_5) ok_root_4_5_11 h12
  have h10 := prepend (f := run_root_4_5) ok_root_4_5_10 h11
  have h9 := prepend (f := run_root_4_5) ok_root_4_5_9 h10
  have h8 := prepend (f := run_root_4_5) ok_root_4_5_8 h9
  have h7 := prepend (f := run_root_4_5) ok_root_4_5_7 h8
  have h6 := prepend (f := run_root_4_5) ok_root_4_5_6 h7
  have h5 := prepend (f := run_root_4_5) ok_root_4_5_5 h6
  have h4 := prepend (f := run_root_4_5) ok_root_4_5_4 h5
  have h3 := prepend (f := run_root_4_5) ok_root_4_5_3 h4
  have h2 := prepend (f := run_root_4_5) ok_root_4_5_2 h3
  have h1 := prepend (f := run_root_4_5) ok_root_4_5_1 h2
  have h0 := prepend (f := run_root_4_5) ok_root_4_5_0 h1
  exact h0

noncomputable def run_root_4_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_11.v).add T3_4.v).add T4_6.v).add v.v) T1_2 T2_11 T3_4 T4_6 v

theorem ok_root_4_6_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.l.v).add T4_6.l.v).add T5_0.l.v) T1_2.l T2_11.l T3_4.l T4_6.l T5_0.l suffix11482 = some suffix11489 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.l.v).add T4_6.l.v).add T5_0.l.v) T1_2.l T2_11.l T3_4.l T4_6.l T5_0.l ([0, 1576265955060558578, 1450965343429195186, 5, 1031330477684865746, 1032795009331491922, 618832712442050314] ++ tail) = some tail from by
      intro tail
      rfl) suffix11489
  | decide +kernel

theorem ok_root_4_6_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.l.v).add T4_6.l.v).add T5_0.r.v) T1_2.l T2_11.l T3_4.l T4_6.l T5_0.r suffix11489 = some suffix11650 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.l.v).add T4_6.l.v).add T5_0.r.v) T1_2.l T2_11.l T3_4.l T4_6.l T5_0.r ([0, 17, 17, 2179748768641218194, 0, 17, 1439, 17, 379, 3882109898736673570, 17, 1693359528049454110, 17, 0, 17, 5, 1139416250241109374, 5, 2873944979967833254, 5, 5, 0, 17, 17, 17, 17, 5, 17, 17, 379, 17, 3431912285642159234, 3873102729060132098, 17, 17, 1270020682308840942, 379, 17, 17, 2878426610422249010, 3427382318715631198, 5, 17, 1252006996463245186, 17, 1810453668066314978, 2350885923746269954, 1495202132440085270, 0, 379, 379, 1439, 1439, 379, 379, 17, 379, 1439, 379, 2359893887380112834, 17, 291, 379, 291, 379, 291, 379, 379, 379, 291, 379, 2125707570087727438, 379, 1351087322212233942, 2368901219707626794, 1206970845787565118, 0, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 17, 0, 31943389767146894, 815157012780342686, 17, 5, 2522778717445419986, 771858419861682002, 5, 121874653415931518, 5, 5, 5, 5, 5300221344816302, 379, 454869244538240278, 664633732061198082, 2104067278180971198, 682156017672255082, 5814672217160806, 379, 5010173671939406, 5, 592514505209018322, 5, 0, 379, 379, 379, 379, 379, 379, 986690468278433570, 379, 379, 379, 17, 379, 607, 379, 2310973586002670838, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 770949003817776586, 1504209631779919426] ++ tail) = some tail from by
      intro tail
      rfl) suffix11650
  | decide +kernel

theorem ok_root_4_6_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.l.v).add T4_6.r.v).add T5_0.l.v) T1_2.l T2_11.l T3_4.l T4_6.r T5_0.l suffix11650 = some suffix11650 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.l.v).add T4_6.r.v).add T5_0.l.v) T1_2.l T2_11.l T3_4.l T4_6.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11650
  | decide +kernel

theorem ok_root_4_6_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.l.v).add T4_6.r.v).add T5_0.r.v) T1_2.l T2_11.l T3_4.l T4_6.r T5_0.r suffix11650 = some suffix11651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.l.v).add T4_6.r.v).add T5_0.r.v) T1_2.l T2_11.l T3_4.l T4_6.r T5_0.r ([2152727900622894546] ++ tail) = some tail from by
      intro tail
      rfl) suffix11651
  | decide +kernel

theorem ok_root_4_6_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_6.l.v).add T5_0.l.v) T1_2.l T2_11.l T3_4.r T4_6.l T5_0.l suffix11651 = some suffix11655 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_6.l.v).add T5_0.l.v) T1_2.l T2_11.l T3_4.r T4_6.l T5_0.l ([0, 2020561087287521334, 1822684479240286214, 1354406333876531774] ++ tail) = some tail from by
      intro tail
      rfl) suffix11655
  | decide +kernel

theorem ok_root_4_6_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_6.l.v).add T5_0.r.v) T1_2.l T2_11.l T3_4.r T4_6.l T5_0.r suffix11655 = some suffix11742 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_6.l.v).add T5_0.r.v) T1_2.l T2_11.l T3_4.r T4_6.l T5_0.r ([0, 2542732988777025542, 4607695196383470066, 2933146765932622946, 3896336964323898350, 5, 2407124094882287622, 2742109801859526662, 3117693896285282310, 0, 1439, 1439, 1439, 2687618418436038662, 1439, 1439, 1439, 1439, 1439, 1439, 379, 2597678358702374918, 3282001892965588998, 1439, 1439, 1, 1, 2623622774969450502, 1, 2804870338342215686, 0, 5, 2878989500636197622, 5, 5, 5, 5, 5, 1255832693707371262, 1517349687135301942, 1445089937727680782, 5, 2058142633980121142, 5, 5, 1228846280172630918, 5, 5, 5, 0, 3450564366494069366, 1439, 3099138846722355770, 3769639191713935730, 1439, 1439, 2418246332741513222, 2814449188650835974, 607, 607, 5, 3108128491996967886, 2121193011365294342, 2508503034316828830, 5, 2463449540388392966, 1439, 379, 2725467878991065350, 379, 1439, 1439, 1, 2760397205686386694, 607, 379, 2307002124220756794, 379, 2085164291706032342, 607, 2031121190700494910, 2427394398123855878, 1579270600579321862, 2128543187310473222, 2255738359936110598, 2580006758331281414, 2453571837816295430] ++ tail) = some tail from by
      intro tail
      rfl) suffix11742
  | decide +kernel

theorem ok_root_4_6_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_6.r.v).add T5_0.l.v) T1_2.l T2_11.l T3_4.r T4_6.r T5_0.l suffix11742 = some suffix11742 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_6.r.v).add T5_0.l.v) T1_2.l T2_11.l T3_4.r T4_6.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11742
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_11
