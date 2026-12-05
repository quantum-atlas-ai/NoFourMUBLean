import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_01.Part007

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_3_4_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.r T3_10.r.r T4_3.l.l T5_4.l.l suffix9882 = some suffix9882 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.r T3_10.r.r T4_3.l.l T5_4.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9882
  | decide +kernel

theorem ok_root_10_3_4_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.r T3_10.r.r T4_3.l.l T5_4.l.r suffix9882 = some suffix9883 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.r T3_10.r.r T4_3.l.l T5_4.l.r ([7485894512196426] ++ tail) = some tail from by
      intro tail
      rfl) suffix9883
  | decide +kernel

theorem ok_root_10_3_4_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.r T3_10.r.r T4_3.l.r T5_4.l.l suffix9883 = some suffix9884 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.r T3_10.r.r T4_3.l.r T5_4.l.l ([593767071611362058] ++ tail) = some tail from by
      intro tail
      rfl) suffix9884
  | decide +kernel

theorem ok_root_10_3_4_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.r T3_10.r.r T4_3.l.r T5_4.l.r suffix9884 = some suffix9885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.r T3_10.r.r T4_3.l.r T5_4.l.r ([71270350259681906] ++ tail) = some tail from by
      intro tail
      rfl) suffix9885
  | decide +kernel

theorem ok_root_10_3_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_10.r.v).add T4_3.l.v).add T5_4.l.v) T1_10.r T2_1.r T3_10.r T4_3.l T5_4.l suffix9584 = some suffix9885 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_1.r T3_10.r T4_3.l T5_4.l suffix9585 = some suffix9885
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9730)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9653)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9651)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9619)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9586)
            · exact ok_root_10_3_4_b28_b0
            · exact ok_root_10_3_4_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9620)
            · exact ok_root_10_3_4_b28_b2
            · exact ok_root_10_3_4_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9652)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9651)
            · exact ok_root_10_3_4_b28_b4
            · exact ok_root_10_3_4_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9652)
            · exact ok_root_10_3_4_b28_b6
            · exact ok_root_10_3_4_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9728)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9686)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9654)
            · exact ok_root_10_3_4_b28_b8
            · exact ok_root_10_3_4_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9697)
            · exact ok_root_10_3_4_b28_b10
            · exact ok_root_10_3_4_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9729)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9728)
            · exact ok_root_10_3_4_b28_b12
            · exact ok_root_10_3_4_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9729)
            · exact ok_root_10_3_4_b28_b14
            · exact ok_root_10_3_4_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9806)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9804)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9770)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9739)
            · exact ok_root_10_3_4_b28_b16
            · exact ok_root_10_3_4_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9771)
            · exact ok_root_10_3_4_b28_b18
            · exact ok_root_10_3_4_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9805)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9804)
            · exact ok_root_10_3_4_b28_b20
            · exact ok_root_10_3_4_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9805)
            · exact ok_root_10_3_4_b28_b22
            · exact ok_root_10_3_4_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9882)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9848)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9816)
            · exact ok_root_10_3_4_b28_b24
            · exact ok_root_10_3_4_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9849)
            · exact ok_root_10_3_4_b28_b26
            · exact ok_root_10_3_4_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9883)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9882)
            · exact ok_root_10_3_4_b28_b28
            · exact ok_root_10_3_4_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9884)
            · exact ok_root_10_3_4_b28_b30
            · exact ok_root_10_3_4_b28_b31

theorem ok_root_10_3_4_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.r.l T4_3.l.l T5_4.r.l suffix9886 = some suffix9919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.r.l T4_3.l.l T5_4.r.l ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix9919
  | decide +kernel

theorem ok_root_10_3_4_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.r.l T4_3.l.l T5_4.r.r suffix9919 = some suffix9951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.r.l T4_3.l.l T5_4.r.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix9951
  | decide +kernel

theorem ok_root_10_3_4_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.r.l T4_3.l.r T5_4.r.l suffix9951 = some suffix9984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.r.l T4_3.l.r T5_4.r.l ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix9984
  | decide +kernel

theorem ok_root_10_3_4_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.r.l T4_3.l.r T5_4.r.r suffix9984 = some suffix10017 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.r.l T4_3.l.r T5_4.r.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix10017
  | decide +kernel

theorem ok_root_10_3_4_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.r.r T4_3.l.l T5_4.r.l suffix10017 = some suffix10018 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.r.r T4_3.l.l T5_4.r.l ([7803094364469634] ++ tail) = some tail from by
      intro tail
      rfl) suffix10018
  | decide +kernel

theorem ok_root_10_3_4_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.r.r T4_3.l.l T5_4.r.r suffix10018 = some suffix10019 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.r.r T4_3.l.l T5_4.r.r ([7521941745170578] ++ tail) = some tail from by
      intro tail
      rfl) suffix10019
  | decide +kernel

theorem ok_root_10_3_4_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.r.r T4_3.l.r T5_4.r.l suffix10019 = some suffix10020 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.r.r T4_3.l.r T5_4.r.l ([404713545691822114] ++ tail) = some tail from by
      intro tail
      rfl) suffix10020
  | decide +kernel

theorem ok_root_10_3_4_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.r.r T4_3.l.r T5_4.r.r suffix10020 = some suffix10021 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.r.r T4_3.l.r T5_4.r.r ([350354030427371274] ++ tail) = some tail from by
      intro tail
      rfl) suffix10021
  | decide +kernel

theorem ok_root_10_3_4_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.r.l T4_3.l.l T5_4.r.l suffix10021 = some suffix10050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.r.l T4_3.l.l T5_4.r.l ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix10050
  | decide +kernel

theorem ok_root_10_3_4_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.r.l T4_3.l.l T5_4.r.r suffix10050 = some suffix10066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.r.l T4_3.l.l T5_4.r.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix10066
  | decide +kernel

theorem ok_root_10_3_4_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.r.l T4_3.l.r T5_4.r.l suffix10066 = some suffix10099 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.r.l T4_3.l.r T5_4.r.l ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix10099
  | decide +kernel

theorem ok_root_10_3_4_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.r.l T4_3.l.r T5_4.r.r suffix10099 = some suffix10127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.r.l T4_3.l.r T5_4.r.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix10127
  | decide +kernel

theorem ok_root_10_3_4_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.r.r T4_3.l.l T5_4.r.l suffix10127 = some suffix10128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.r.r T4_3.l.l T5_4.r.l ([7706573857765610] ++ tail) = some tail from by
      intro tail
      rfl) suffix10128
  | decide +kernel

theorem ok_root_10_3_4_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.r.r T4_3.l.l T5_4.r.r suffix10128 = some suffix10129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.r.r T4_3.l.l T5_4.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix10129
  | decide +kernel

theorem ok_root_10_3_4_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.r.r T4_3.l.r T5_4.r.l suffix10129 = some suffix10130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.r.r T4_3.l.r T5_4.r.l ([17377641443096498] ++ tail) = some tail from by
      intro tail
      rfl) suffix10130
  | decide +kernel

theorem ok_root_10_3_4_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.r.r T4_3.l.r T5_4.r.r suffix10130 = some suffix10131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.r.r T4_3.l.r T5_4.r.r ([8071714571261626] ++ tail) = some tail from by
      intro tail
      rfl) suffix10131
  | decide +kernel

theorem ok_root_10_3_4_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.r.l T4_3.l.l T5_4.r.l suffix10131 = some suffix10164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.r.l T4_3.l.l T5_4.r.l ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix10164
  | decide +kernel

theorem ok_root_10_3_4_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.r.l T4_3.l.l T5_4.r.r suffix10164 = some suffix10197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.r.l T4_3.l.l T5_4.r.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 6043439111904358, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix10197
  | decide +kernel

theorem ok_root_10_3_4_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.r.l T4_3.l.r T5_4.r.l suffix10197 = some suffix10230 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.r.l T4_3.l.r T5_4.r.l ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix10230
  | decide +kernel

theorem ok_root_10_3_4_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.r.l T4_3.l.r T5_4.r.r suffix10230 = some suffix10263 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.r.l T4_3.l.r T5_4.r.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix10263
  | decide +kernel

theorem ok_root_10_3_4_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.r.r T4_3.l.l T5_4.r.l suffix10263 = some suffix10264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.r.r T4_3.l.l T5_4.r.l ([7142915620846378] ++ tail) = some tail from by
      intro tail
      rfl) suffix10264
  | decide +kernel

theorem ok_root_10_3_4_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.r.r T4_3.l.l T5_4.r.r suffix10264 = some suffix10265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.r.r T4_3.l.l T5_4.r.r ([6879436716472858] ++ tail) = some tail from by
      intro tail
      rfl) suffix10265
  | decide +kernel

theorem ok_root_10_3_4_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.r.r T4_3.l.r T5_4.r.l suffix10265 = some suffix10266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.r.r T4_3.l.r T5_4.r.l ([323089625679657426] ++ tail) = some tail from by
      intro tail
      rfl) suffix10266
  | decide +kernel

theorem ok_root_10_3_4_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.r.r T4_3.l.r T5_4.r.r suffix10266 = some suffix10267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.r.r T4_3.l.r T5_4.r.r ([268721413047711914] ++ tail) = some tail from by
      intro tail
      rfl) suffix10267
  | decide +kernel

theorem ok_root_10_3_4_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.r.l T4_3.l.l T5_4.r.l suffix10267 = some suffix10300 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.r.l T4_3.l.l T5_4.r.l ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 21, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix10300
  | decide +kernel

theorem ok_root_10_3_4_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.r.l T4_3.l.l T5_4.r.r suffix10300 = some suffix10330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.r.l T4_3.l.l T5_4.r.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix10330
  | decide +kernel

theorem ok_root_10_3_4_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.r.l T4_3.l.r T5_4.r.l suffix10330 = some suffix10363 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.r.l T4_3.l.r T5_4.r.l ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix10363
  | decide +kernel

theorem ok_root_10_3_4_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.r.l T4_3.l.r T5_4.r.r suffix10363 = some suffix10396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.r.l T4_3.l.r T5_4.r.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix10396
  | decide +kernel

theorem ok_root_10_3_4_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.r.r T4_3.l.l T5_4.r.l suffix10396 = some suffix10397 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.r.r T4_3.l.l T5_4.r.l ([7222406984366658] ++ tail) = some tail from by
      intro tail
      rfl) suffix10397
  | decide +kernel

theorem ok_root_10_3_4_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.r.r T4_3.l.l T5_4.r.r suffix10397 = some suffix10398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.r.r T4_3.l.l T5_4.r.r ([7020419068074346] ++ tail) = some tail from by
      intro tail
      rfl) suffix10398
  | decide +kernel

theorem ok_root_10_3_4_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.r.r T4_3.l.r T5_4.r.l suffix10398 = some suffix10399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.r.r T4_3.l.r T5_4.r.l ([7872982475028810] ++ tail) = some tail from by
      intro tail
      rfl) suffix10399
  | decide +kernel

theorem ok_root_10_3_4_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.r.r T4_3.l.r T5_4.r.r suffix10399 = some suffix10400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.r.r T4_3.l.r T5_4.r.r ([7574336395204666] ++ tail) = some tail from by
      intro tail
      rfl) suffix10400
  | decide +kernel

theorem ok_root_10_3_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_10.r.v).add T4_3.l.v).add T5_4.r.v) T1_10.r T2_1.r T3_10.r T4_3.l T5_4.r suffix9885 = some suffix10400 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_1.r T3_10.r T4_3.l T5_4.r suffix9886 = some suffix10400
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10131)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10021)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10017)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9951)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9919)
            · exact ok_root_10_3_4_b29_b0
            · exact ok_root_10_3_4_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9984)
            · exact ok_root_10_3_4_b29_b2
            · exact ok_root_10_3_4_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10019)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10018)
            · exact ok_root_10_3_4_b29_b4
            · exact ok_root_10_3_4_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10020)
            · exact ok_root_10_3_4_b29_b6
            · exact ok_root_10_3_4_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10127)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10066)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10050)
            · exact ok_root_10_3_4_b29_b8
            · exact ok_root_10_3_4_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10099)
            · exact ok_root_10_3_4_b29_b10
            · exact ok_root_10_3_4_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10129)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10128)
            · exact ok_root_10_3_4_b29_b12
            · exact ok_root_10_3_4_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10130)
            · exact ok_root_10_3_4_b29_b14
            · exact ok_root_10_3_4_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10267)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10263)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10197)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10164)
            · exact ok_root_10_3_4_b29_b16
            · exact ok_root_10_3_4_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10230)
            · exact ok_root_10_3_4_b29_b18
            · exact ok_root_10_3_4_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10265)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10264)
            · exact ok_root_10_3_4_b29_b20
            · exact ok_root_10_3_4_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10266)
            · exact ok_root_10_3_4_b29_b22
            · exact ok_root_10_3_4_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10396)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10330)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10300)
            · exact ok_root_10_3_4_b29_b24
            · exact ok_root_10_3_4_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10363)
            · exact ok_root_10_3_4_b29_b26
            · exact ok_root_10_3_4_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10398)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10397)
            · exact ok_root_10_3_4_b29_b28
            · exact ok_root_10_3_4_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10399)
            · exact ok_root_10_3_4_b29_b30
            · exact ok_root_10_3_4_b29_b31

theorem ok_root_10_3_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_10.r.v).add T4_3.r.v).add T5_4.l.v) T1_10.r T2_1.r T3_10.r T4_3.r T5_4.l suffix10400 = some suffix10472 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_10.r.v).add T4_3.r.v).add T5_4.l.v) T1_10.r T2_1.r T3_10.r T4_3.r T5_4.l ([0, 2409282185533777898, 2139207022740051538, 2085163690116179786, 1742890230323688874, 738586624836630386, 2346371587892816370, 0, 1175, 203, 2076156559631873146, 1125887198957139714, 203, 1760904259491460522, 203, 2049134893206828242, 203, 1008740858016560874, 203, 1283522351375185298, 1175, 203, 1968069657608181218, 1859983309568193882, 1175, 1175, 1184301975622121146, 1445651620115928858, 203, 1859983258095588794, 1742889710800876850, 873245497970653242, 203, 1134823849318151922, 1080666442128422562, 2391408039475394170, 1035480474211703138, 2004098076904139058, 0, 1634803470059320706, 203, 1950055701530522794, 203, 891594517063399130, 203, 1152917936529134970, 931, 203, 17, 931, 17, 203, 17, 931, 203, 1760904075009209738, 931, 765123965617174562, 203, 1026693512290105050, 981543304355116690, 931, 203, 931, 931, 666018428586293258, 203, 17, 931, 2076156057456047570, 603187686944995562, 1143910033113610114] ++ tail) = some tail from by
      intro tail
      rfl) suffix10472
  | decide +kernel

theorem ok_root_10_3_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_10.r.v).add T4_3.r.v).add T5_4.r.v) T1_10.r T2_1.r T3_10.r T4_3.r T5_4.r suffix10472 = some suffix10629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_10.r.v).add T4_3.r.v).add T5_4.r.v) T1_10.r T2_1.r T3_10.r T4_3.r T5_4.r ([0, 1850976835785405522, 1535725076878340574, 2346372957845336910, 2166229161981038886, 945611744863057554, 864239427965154658, 1400616847865787302, 1044832683743441214, 2013106542965215910, 1805941157926654078, 549224635187590706, 494900295680128282, 0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 1152680167328446042, 203, 203, 203, 203, 203, 203, 203, 203, 203, 0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 2139206636654793826, 1877998081874489806, 828060148537751594, 737663130338850546, 1292379570531464858, 1193001732787926346, 0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 1778918666968486854, 1472674115918672182, 467763468540311482, 404414419146110618, 945549674629035570, 873211018191303930] ++ tail) = some tail from by
      intro tail
      rfl) suffix10629
  | decide +kernel

theorem ok_root_10_3_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_1.v).add T3_10.v).add T4_3.v).add T5_4.v) T1_10 T2_1 T3_10 T4_3 T5_4 suffix4492 = some suffix10629 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_1 T3_10 T4_3 T5_4 suffix4493 = some suffix10629
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4954)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4714)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4698)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4696)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4594)
            · exact ok_root_10_3_4_b0
            · exact ok_root_10_3_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4697)
            · exact ok_root_10_3_4_b2
            · exact ok_root_10_3_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4713)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4703)
            · exact ok_root_10_3_4_b4
            · exact ok_root_10_3_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4713)
            · exact ok_root_10_3_4_b6
            · exact ok_root_10_3_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4933)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4929)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4858)
            · exact ok_root_10_3_4_b8
            · exact ok_root_10_3_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4932)
            · exact ok_root_10_3_4_b10
            · exact ok_root_10_3_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4952)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4942)
            · exact ok_root_10_3_4_b12
            · exact ok_root_10_3_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4953)
            · exact ok_root_10_3_4_b14
            · exact ok_root_10_3_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7272)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6642)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6458)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5540)
            · exact ok_root_10_3_4_b16
            · exact ok_root_10_3_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6490)
            · exact ok_root_10_3_4_b18
            · exact ok_root_10_3_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7188)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6760)
            · exact ok_root_10_3_4_b20
            · exact ok_root_10_3_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7191)
            · exact ok_root_10_3_4_b22
            · exact ok_root_10_3_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9584)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9136)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8190)
            · exact ok_root_10_3_4_b24
            · exact ok_root_10_3_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9309)
            · exact ok_root_10_3_4_b26
            · exact ok_root_10_3_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10400)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9885)
            · exact ok_root_10_3_4_b28
            · exact ok_root_10_3_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10472)
            · exact ok_root_10_3_4_b30
            · exact ok_root_10_3_4_b31

theorem ok_root_10_3_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.l.v).add T4_3.l.v).add T5_5.l.v) T1_10.l T2_1.l T3_10.l T4_3.l T5_5.l suffix10630 = some suffix10632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.l.v).add T4_3.l.v).add T5_5.l.v) T1_10.l T2_1.l T3_10.l T4_3.l T5_5.l ([0, 1966898308030410758] ++ tail) = some tail from by
      intro tail
      rfl) suffix10632
  | decide +kernel

theorem ok_root_10_3_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.l.v).add T4_3.l.v).add T5_5.r.v) T1_10.l T2_1.l T3_10.l T4_3.l T5_5.r suffix10632 = some suffix10632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.l.v).add T4_3.l.v).add T5_5.r.v) T1_10.l T2_1.l T3_10.l T4_3.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10632
  | decide +kernel

theorem ok_root_10_3_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.l.v).add T4_3.r.v).add T5_5.l.v) T1_10.l T2_1.l T3_10.l T4_3.r T5_5.l suffix10632 = some suffix10633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.l.v).add T4_3.r.v).add T5_5.l.v) T1_10.l T2_1.l T3_10.l T4_3.r T5_5.l ([2975316948406104070] ++ tail) = some tail from by
      intro tail
      rfl) suffix10633
  | decide +kernel

theorem ok_root_10_3_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.l.v).add T4_3.r.v).add T5_5.r.v) T1_10.l T2_1.l T3_10.l T4_3.r T5_5.r suffix10633 = some suffix10633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.l.v).add T4_3.r.v).add T5_5.r.v) T1_10.l T2_1.l T3_10.l T4_3.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10633
  | decide +kernel

theorem ok_root_10_3_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_3.l.v).add T5_5.l.v) T1_10.l T2_1.l T3_10.r T4_3.l T5_5.l suffix10633 = some suffix10634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_3.l.v).add T5_5.l.v) T1_10.l T2_1.l T3_10.r T4_3.l T5_5.l ([893805634363847978] ++ tail) = some tail from by
      intro tail
      rfl) suffix10634
  | decide +kernel

theorem ok_root_10_3_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_3.l.v).add T5_5.r.v) T1_10.l T2_1.l T3_10.r T4_3.l T5_5.r suffix10634 = some suffix10634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_3.l.v).add T5_5.r.v) T1_10.l T2_1.l T3_10.r T4_3.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10634
  | decide +kernel

theorem ok_root_10_3_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_3.r.v).add T5_5.l.v) T1_10.l T2_1.l T3_10.r T4_3.r T5_5.l suffix10634 = some suffix10635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_3.r.v).add T5_5.l.v) T1_10.l T2_1.l T3_10.r T4_3.r T5_5.l ([2300119716191720174] ++ tail) = some tail from by
      intro tail
      rfl) suffix10635
  | decide +kernel

theorem ok_root_10_3_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_3.r.v).add T5_5.r.v) T1_10.l T2_1.l T3_10.r T4_3.r T5_5.r suffix10635 = some suffix10635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_3.r.v).add T5_5.r.v) T1_10.l T2_1.l T3_10.r T4_3.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10635
  | decide +kernel

theorem ok_root_10_3_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_3.l.v).add T5_5.l.v) T1_10.l T2_1.r T3_10.l T4_3.l T5_5.l suffix10635 = some suffix10636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_3.l.v).add T5_5.l.v) T1_10.l T2_1.r T3_10.l T4_3.l T5_5.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix10636
  | decide +kernel

theorem ok_root_10_3_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_3.l.v).add T5_5.r.v) T1_10.l T2_1.r T3_10.l T4_3.l T5_5.r suffix10636 = some suffix10636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_3.l.v).add T5_5.r.v) T1_10.l T2_1.r T3_10.l T4_3.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10636
  | decide +kernel

theorem ok_root_10_3_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_3.r.v).add T5_5.l.v) T1_10.l T2_1.r T3_10.l T4_3.r T5_5.l suffix10636 = some suffix10636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_3.r.v).add T5_5.l.v) T1_10.l T2_1.r T3_10.l T4_3.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10636
  | decide +kernel

theorem ok_root_10_3_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_3.r.v).add T5_5.r.v) T1_10.l T2_1.r T3_10.l T4_3.r T5_5.r suffix10636 = some suffix10636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_3.r.v).add T5_5.r.v) T1_10.l T2_1.r T3_10.l T4_3.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10636
  | decide +kernel

theorem ok_root_10_3_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_3.l.v).add T5_5.l.v) T1_10.l T2_1.r T3_10.r T4_3.l T5_5.l suffix10636 = some suffix10637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_3.l.v).add T5_5.l.v) T1_10.l T2_1.r T3_10.r T4_3.l T5_5.l ([7549807283303358] ++ tail) = some tail from by
      intro tail
      rfl) suffix10637
  | decide +kernel

theorem ok_root_10_3_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_3.l.v).add T5_5.r.v) T1_10.l T2_1.r T3_10.r T4_3.l T5_5.r suffix10637 = some suffix10637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_3.l.v).add T5_5.r.v) T1_10.l T2_1.r T3_10.r T4_3.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10637
  | decide +kernel

theorem ok_root_10_3_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_3.r.v).add T5_5.l.v) T1_10.l T2_1.r T3_10.r T4_3.r T5_5.l suffix10637 = some suffix10637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_3.r.v).add T5_5.l.v) T1_10.l T2_1.r T3_10.r T4_3.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10637
  | decide +kernel

theorem ok_root_10_3_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_3.r.v).add T5_5.r.v) T1_10.l T2_1.r T3_10.r T4_3.r T5_5.r suffix10637 = some suffix10637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_3.r.v).add T5_5.r.v) T1_10.l T2_1.r T3_10.r T4_3.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10637
  | decide +kernel

theorem ok_root_10_3_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.l.v).add T4_3.l.v).add T5_5.l.v) T1_10.r T2_1.l T3_10.l T4_3.l T5_5.l suffix10637 = some suffix10755 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.l.v).add T4_3.l.v).add T5_5.l.v) T1_10.r T2_1.l T3_10.l T4_3.l T5_5.l ([0, 4049413361384908178, 4257955532026216958, 2639170950825424114, 2833507062212719478, 3824655592741438498, 4096089828508328118, 0, 2057950124100325494, 3754911129270829062, 1019172509358974538, 1814852467095629830, 1051, 1051, 1051, 1051, 1051, 1051, 996144338049189658, 203, 1115224200299147822, 0, 2535437211947569262, 203, 1051, 1051, 1051, 1051, 1051, 203, 1051, 203, 2057545427216420870, 203, 2508160450671177734, 2245311635737923590, 17, 4355455826191570210, 2490498395256559658, 0, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 2495001721034036166, 3553348367936247818, 4202790835840627686, 0, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1675346177218840514, 0, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 295, 1051, 203, 1051, 203, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 295, 1051, 295, 295, 1051, 1051, 295, 1051, 1990845175856885846] ++ tail) = some tail from by
      intro tail
      rfl) suffix10755
  | decide +kernel

theorem ok_root_10_3_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.l.v).add T4_3.l.v).add T5_5.r.v) T1_10.r T2_1.l T3_10.l T4_3.l T5_5.r suffix10755 = some suffix10756 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.l.v).add T4_3.l.v).add T5_5.r.v) T1_10.r T2_1.l T3_10.l T4_3.l T5_5.r ([1945650416217748038] ++ tail) = some tail from by
      intro tail
      rfl) suffix10756
  | decide +kernel

theorem ok_root_10_3_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.l.v).add T4_3.r.v).add T5_5.l.v) T1_10.r T2_1.l T3_10.l T4_3.r T5_5.l suffix10756 = some suffix10793 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.l.v).add T4_3.r.v).add T5_5.l.v) T1_10.r T2_1.l T3_10.l T4_3.r T5_5.l ([0, 3264185040647405574, 2948915363404652550, 4546159520091734174, 4225096064182514410, 2866385806953943046, 4321269706961141766, 0, 1051, 1051, 1051, 1051, 295, 1051, 295, 295, 1051, 1051, 2760423465057878022, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 295, 295, 295, 295, 295, 295, 295, 295, 2569508828587692038, 3011921365758214150, 2723308299996856326] ++ tail) = some tail from by
      intro tail
      rfl) suffix10793
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_01
