import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell09_10.Part007

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_1_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.r.v).add T4_1.l.v).add T5_8.l.v) T1_9.r T2_10.r T3_3.r T4_1.l T5_8.l suffix9743 = some suffix9743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.r.v).add T4_1.l.v).add T5_8.l.v) T1_9.r T2_10.r T3_3.r T4_1.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9743
  | decide +kernel

theorem ok_root_3_1_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.r.v).add T4_1.l.v).add T5_8.r.v) T1_9.r T2_10.r T3_3.r T4_1.l T5_8.r suffix9743 = some suffix9744 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.r.v).add T4_1.l.v).add T5_8.r.v) T1_9.r T2_10.r T3_3.r T4_1.l T5_8.r ([2659800592752298794] ++ tail) = some tail from by
      intro tail
      rfl) suffix9744
  | decide +kernel

theorem ok_root_3_1_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.r.v).add T4_1.r.v).add T5_8.l.v) T1_9.r T2_10.r T3_3.r T4_1.r T5_8.l suffix9744 = some suffix9745 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.r.v).add T4_1.r.v).add T5_8.l.v) T1_9.r T2_10.r T3_3.r T4_1.r T5_8.l ([2110906924830492386] ++ tail) = some tail from by
      intro tail
      rfl) suffix9745
  | decide +kernel

theorem ok_root_3_1_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.r.v).add T4_1.r.v).add T5_8.r.v) T1_9.r T2_10.r T3_3.r T4_1.r T5_8.r suffix9745 = some suffix9842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.r.v).add T4_1.r.v).add T5_8.r.v) T1_9.r T2_10.r T3_3.r T4_1.r T5_8.r ([0, 9, 0, 1139, 95, 95, 95, 1139, 1139, 1139, 1139, 1139, 1139, 1139, 95, 1139, 2159783467975586922, 0, 95, 95, 483, 95, 1139, 1139, 1139, 483, 1139, 483, 1139, 483, 1139, 1139, 1139, 1139, 1139, 95, 1139, 95, 1139, 1139, 1247, 1139, 1139, 483, 1139, 483, 1139, 1139, 1139, 9, 9, 0, 1139, 9, 1139, 1139, 1139, 9, 9, 1139, 9, 367566243252123842, 0, 1139, 1139, 1139, 483, 1139, 1139, 1139, 1139, 1139, 1139, 1139, 483, 1139, 1139, 1139, 9, 9, 9, 0, 9, 9, 1247, 483, 1247, 1247, 1139, 9, 483, 1139, 1247, 1247, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix9842
  | decide +kernel

theorem ok_root_3_1_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_10.v).add T3_3.v).add T4_1.v).add T5_8.v) T1_9 T2_10 T3_3 T4_1 T5_8 suffix5427 = some suffix9842 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_10 T3_3 T4_1 T5_8 suffix5428 = some suffix9842
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8435)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7585)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7396)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5977)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5523)
            · exact ok_root_3_1_8_b0
            · exact ok_root_3_1_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6356)
            · exact ok_root_3_1_8_b2
            · exact ok_root_3_1_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7405)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7397)
            · exact ok_root_3_1_8_b4
            · exact ok_root_3_1_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7410)
            · exact ok_root_3_1_8_b6
            · exact ok_root_3_1_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8322)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7742)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7588)
            · exact ok_root_3_1_8_b8
            · exact ok_root_3_1_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7750)
            · exact ok_root_3_1_8_b10
            · exact ok_root_3_1_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8326)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8322)
            · exact ok_root_3_1_8_b12
            · exact ok_root_3_1_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8327)
            · exact ok_root_3_1_8_b14
            · exact ok_root_3_1_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9402)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9243)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8448)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8439)
            · exact ok_root_3_1_8_b16
            · exact ok_root_3_1_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8590)
            · exact ok_root_3_1_8_b18
            · exact ok_root_3_1_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9244)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9243)
            · exact ok_root_3_1_8_b20
            · exact ok_root_3_1_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9250)
            · exact ok_root_3_1_8_b22
            · exact ok_root_3_1_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9743)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9410)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9403)
            · exact ok_root_3_1_8_b24
            · exact ok_root_3_1_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9417)
            · exact ok_root_3_1_8_b26
            · exact ok_root_3_1_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9744)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9743)
            · exact ok_root_3_1_8_b28
            · exact ok_root_3_1_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9745)
            · exact ok_root_3_1_8_b30
            · exact ok_root_3_1_8_b31

theorem ok_root_3_1_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_1.l.v).add T5_9.l.v) T1_9.l T2_10.l T3_3.l T4_1.l T5_9.l suffix9843 = some suffix9860 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_1.l.v).add T5_9.l.v) T1_9.l T2_10.l T3_3.l T4_1.l T5_9.l ([0, 3790044655073106818, 5, 3281129727447801254, 3334465104140836262, 3753549819902172190, 5, 3663592777297435634, 5, 3754771840237575582, 3736687493739715822, 3083762690540314622, 3434893593188245470, 3718215475423878670, 3245830970594566078, 3529425599858745054, 3700183836747898238] ++ tail) = some tail from by
      intro tail
      rfl) suffix9860
  | decide +kernel

theorem ok_root_3_1_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_1.l.v).add T5_9.r.v) T1_9.l T2_10.l T3_3.l T4_1.l T5_9.r suffix9860 = some suffix9860 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_1.l.v).add T5_9.r.v) T1_9.l T2_10.l T3_3.l T4_1.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9860
  | decide +kernel

theorem ok_root_3_1_9_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_1.r.l T5_9.l.l suffix9861 = some suffix9862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_1.r.l T5_9.l.l ([4312030860388866530] ++ tail) = some tail from by
      intro tail
      rfl) suffix9862
  | decide +kernel

theorem ok_root_3_1_9_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_1.r.l T5_9.l.r suffix9862 = some suffix9862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_1.r.l T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9862
  | decide +kernel

theorem ok_root_3_1_9_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_1.r.r T5_9.l.l suffix9862 = some suffix9863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_1.r.r T5_9.l.l ([4608652473853785866] ++ tail) = some tail from by
      intro tail
      rfl) suffix9863
  | decide +kernel

theorem ok_root_3_1_9_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_1.r.r T5_9.l.r suffix9863 = some suffix9863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_1.r.r T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9863
  | decide +kernel

theorem ok_root_3_1_9_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_1.r.l T5_9.l.l suffix9863 = some suffix9864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_1.r.l T5_9.l.l ([4276090453553584394] ++ tail) = some tail from by
      intro tail
      rfl) suffix9864
  | decide +kernel

theorem ok_root_3_1_9_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_1.r.l T5_9.l.r suffix9864 = some suffix9864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_1.r.l T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9864
  | decide +kernel

theorem ok_root_3_1_9_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_1.r.r T5_9.l.l suffix9864 = some suffix9865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_1.r.r T5_9.l.l ([4608820076094076394] ++ tail) = some tail from by
      intro tail
      rfl) suffix9865
  | decide +kernel

theorem ok_root_3_1_9_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_1.r.r T5_9.l.r suffix9865 = some suffix9865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_1.r.r T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9865
  | decide +kernel

theorem ok_root_3_1_9_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_1.r.l T5_9.l.l suffix9865 = some suffix9898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_1.r.l T5_9.l.l ([0, 95, 4608986639094536570, 95, 483, 95, 4599997165119478066, 95, 483, 95, 4608564654438930778, 347, 483, 95, 1139, 95, 483, 95, 95, 95, 95, 95, 95, 95, 95, 95, 483, 95, 347, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix9898
  | decide +kernel

theorem ok_root_3_1_9_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_1.r.l T5_9.l.r suffix9898 = some suffix9899 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_1.r.l T5_9.l.r ([4176324995024165690] ++ tail) = some tail from by
      intro tail
      rfl) suffix9899
  | decide +kernel

theorem ok_root_3_1_9_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_1.r.r T5_9.l.l suffix9899 = some suffix9932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_1.r.r T5_9.l.l ([0, 347, 347, 347, 347, 95, 483, 347, 483, 347, 347, 347, 347, 347, 483, 347, 483, 95, 347, 347, 347, 95, 95, 95, 347, 95, 347, 347, 347, 95, 347, 347, 347] ++ tail) = some tail from by
      intro tail
      rfl) suffix9932
  | decide +kernel

theorem ok_root_3_1_9_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_1.r.r T5_9.l.r suffix9932 = some suffix9933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_1.r.r T5_9.l.r ([4607856680963946842] ++ tail) = some tail from by
      intro tail
      rfl) suffix9933
  | decide +kernel

theorem ok_root_3_1_9_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_1.r.l T5_9.l.l suffix9933 = some suffix9964 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_1.r.l T5_9.l.l ([0, 95, 5, 95, 4608670319316834154, 95, 95, 95, 1139, 95, 1139, 1139, 1139, 1139, 1139, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 1139, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix9964
  | decide +kernel

theorem ok_root_3_1_9_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_1.r.l T5_9.l.r suffix9964 = some suffix9965 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_1.r.l T5_9.l.r ([4149435682009389690] ++ tail) = some tail from by
      intro tail
      rfl) suffix9965
  | decide +kernel

theorem ok_root_3_1_9_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_1.r.r T5_9.l.l suffix9965 = some suffix9996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_1.r.r T5_9.l.l ([0, 95, 483, 483, 483, 4608085834917975058, 4391675687326606022, 483, 483, 483, 483, 1139, 1139, 483, 4355444631707681702, 95, 95, 95, 483, 95, 95, 95, 483, 95, 95, 95, 483, 95, 483, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix9996
  | decide +kernel

theorem ok_root_3_1_9_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_1.r.r T5_9.l.r suffix9996 = some suffix9997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_1.r.r T5_9.l.r ([4608068207826393170] ++ tail) = some tail from by
      intro tail
      rfl) suffix9997
  | decide +kernel

theorem ok_root_3_1_9_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_1.r.l T5_9.l.l suffix9997 = some suffix9998 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_1.r.l T5_9.l.l ([4303946515665132606] ++ tail) = some tail from by
      intro tail
      rfl) suffix9998
  | decide +kernel

theorem ok_root_3_1_9_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_1.r.l T5_9.l.r suffix9998 = some suffix9999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_1.r.l T5_9.l.r ([4222617865678756902] ++ tail) = some tail from by
      intro tail
      rfl) suffix9999
  | decide +kernel

theorem ok_root_3_1_9_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_1.r.r T5_9.l.l suffix9999 = some suffix10000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_1.r.r T5_9.l.l ([4609592770402203954] ++ tail) = some tail from by
      intro tail
      rfl) suffix10000
  | decide +kernel

theorem ok_root_3_1_9_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_1.r.r T5_9.l.r suffix10000 = some suffix10001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_1.r.r T5_9.l.r ([4609522324415437466] ++ tail) = some tail from by
      intro tail
      rfl) suffix10001
  | decide +kernel

theorem ok_root_3_1_9_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_1.r.l T5_9.l.l suffix10001 = some suffix10002 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_1.r.l T5_9.l.l ([4240896726203898698] ++ tail) = some tail from by
      intro tail
      rfl) suffix10002
  | decide +kernel

theorem ok_root_3_1_9_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_1.r.l T5_9.l.r suffix10002 = some suffix10002 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_1.r.l T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10002
  | decide +kernel

theorem ok_root_3_1_9_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_1.r.r T5_9.l.l suffix10002 = some suffix10003 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_1.r.r T5_9.l.l ([4609698967436310554] ++ tail) = some tail from by
      intro tail
      rfl) suffix10003
  | decide +kernel

theorem ok_root_3_1_9_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_1.r.r T5_9.l.r suffix10003 = some suffix10004 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_1.r.r T5_9.l.r ([4609593216893835730] ++ tail) = some tail from by
      intro tail
      rfl) suffix10004
  | decide +kernel

theorem ok_root_3_1_9_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_1.r.l T5_9.l.l suffix10004 = some suffix10037 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_1.r.l T5_9.l.l ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix10037
  | decide +kernel

theorem ok_root_3_1_9_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_1.r.l T5_9.l.r suffix10037 = some suffix10038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_1.r.l T5_9.l.r ([4150155986201484622] ++ tail) = some tail from by
      intro tail
      rfl) suffix10038
  | decide +kernel

theorem ok_root_3_1_9_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_1.r.r T5_9.l.l suffix10038 = some suffix10071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_1.r.r T5_9.l.l ([0, 95, 95, 95, 347, 95, 95, 95, 95, 95, 347, 347, 347, 95, 95, 95, 347, 95, 95, 95, 347, 95, 95, 95, 95, 95, 95, 95, 347, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix10071
  | decide +kernel

theorem ok_root_3_1_9_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_1.r.r T5_9.l.r suffix10071 = some suffix10072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_1.r.r T5_9.l.r ([4608818997801278322] ++ tail) = some tail from by
      intro tail
      rfl) suffix10072
  | decide +kernel

theorem ok_root_3_1_9_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_1.r.l T5_9.l.l suffix10072 = some suffix10105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_1.r.l T5_9.l.l ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix10105
  | decide +kernel

theorem ok_root_3_1_9_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_1.r.l T5_9.l.r suffix10105 = some suffix10106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_1.r.l T5_9.l.r ([4105182039043480702] ++ tail) = some tail from by
      intro tail
      rfl) suffix10106
  | decide +kernel

theorem ok_root_3_1_9_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_1.r.r T5_9.l.l suffix10106 = some suffix10139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_1.r.r T5_9.l.l ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix10139
  | decide +kernel

theorem ok_root_3_1_9_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_1.r.r T5_9.l.r suffix10139 = some suffix10140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_1.r.r T5_9.l.r ([4608977894067337842] ++ tail) = some tail from by
      intro tail
      rfl) suffix10140
  | decide +kernel

theorem ok_root_3_1_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_1.r.v).add T5_9.l.v) T1_9.l T2_10.l T3_3.l T4_1.r T5_9.l suffix9860 = some suffix10140 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_10.l T3_3.l T4_1.r T5_9.l suffix9861 = some suffix10140
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9997)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9865)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9863)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9862)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9862)
            · exact ok_root_3_1_9_b2_b0
            · exact ok_root_3_1_9_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9863)
            · exact ok_root_3_1_9_b2_b2
            · exact ok_root_3_1_9_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9864)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9864)
            · exact ok_root_3_1_9_b2_b4
            · exact ok_root_3_1_9_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9865)
            · exact ok_root_3_1_9_b2_b6
            · exact ok_root_3_1_9_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9933)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9899)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9898)
            · exact ok_root_3_1_9_b2_b8
            · exact ok_root_3_1_9_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9932)
            · exact ok_root_3_1_9_b2_b10
            · exact ok_root_3_1_9_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9965)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9964)
            · exact ok_root_3_1_9_b2_b12
            · exact ok_root_3_1_9_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9996)
            · exact ok_root_3_1_9_b2_b14
            · exact ok_root_3_1_9_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10004)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10001)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9999)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9998)
            · exact ok_root_3_1_9_b2_b16
            · exact ok_root_3_1_9_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10000)
            · exact ok_root_3_1_9_b2_b18
            · exact ok_root_3_1_9_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10002)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10002)
            · exact ok_root_3_1_9_b2_b20
            · exact ok_root_3_1_9_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10003)
            · exact ok_root_3_1_9_b2_b22
            · exact ok_root_3_1_9_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10072)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10038)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10037)
            · exact ok_root_3_1_9_b2_b24
            · exact ok_root_3_1_9_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10071)
            · exact ok_root_3_1_9_b2_b26
            · exact ok_root_3_1_9_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10105)
            · exact ok_root_3_1_9_b2_b28
            · exact ok_root_3_1_9_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10139)
            · exact ok_root_3_1_9_b2_b30
            · exact ok_root_3_1_9_b2_b31

theorem ok_root_3_1_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_1.r.v).add T5_9.r.v) T1_9.l T2_10.l T3_3.l T4_1.r T5_9.r suffix10140 = some suffix10141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_1.r.v).add T5_9.r.v) T1_9.l T2_10.l T3_3.l T4_1.r T5_9.r ([3942234614180879430] ++ tail) = some tail from by
      intro tail
      rfl) suffix10141
  | decide +kernel

theorem ok_root_3_1_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_1.l.v).add T5_9.l.v) T1_9.l T2_10.l T3_3.r T4_1.l T5_9.l suffix10141 = some suffix10144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_1.l.v).add T5_9.l.v) T1_9.l T2_10.l T3_3.r T4_1.l T5_9.l ([0, 3744701748472716122, 3637441931300052494] ++ tail) = some tail from by
      intro tail
      rfl) suffix10144
  | decide +kernel

theorem ok_root_3_1_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_1.l.v).add T5_9.r.v) T1_9.l T2_10.l T3_3.r T4_1.l T5_9.r suffix10144 = some suffix10144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_1.l.v).add T5_9.r.v) T1_9.l T2_10.l T3_3.r T4_1.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10144
  | decide +kernel

theorem ok_root_3_1_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_1.r.v).add T5_9.l.v) T1_9.l T2_10.l T3_3.r T4_1.r T5_9.l suffix10144 = some suffix10223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_1.r.v).add T5_9.l.v) T1_9.l T2_10.l T3_3.r T4_1.r T5_9.l ([0, 4249148355424295026, 4608978800657945882, 4284579576337668306, 4122528716720970218, 0, 1139, 95, 21, 21, 21, 1139, 1139, 483, 483, 1139, 1139, 4608262082390038394, 4608407921976939570, 4204859596738665098, 4609796252446857010, 0, 95, 95, 95, 4510822536124045826, 95, 1139, 95, 95, 1139, 1139, 95, 95, 95, 95, 95, 95, 95, 95, 1139, 95, 1139, 4078204816663256026, 0, 95, 95, 95, 483, 4609382836435490666, 21, 95, 95, 95, 483, 1139, 1139, 1139, 1139, 95, 95, 95, 95, 95, 21, 4609558509129332506, 21, 95, 95, 95, 95, 95, 1139, 483, 483, 4609119125166479762, 4222646146431982386, 4609384660027192598, 4609242673918826738] ++ tail) = some tail from by
      intro tail
      rfl) suffix10223
  | decide +kernel

theorem ok_root_3_1_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_1.r.v).add T5_9.r.v) T1_9.l T2_10.l T3_3.r T4_1.r T5_9.r suffix10223 = some suffix10224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_1.r.v).add T5_9.r.v) T1_9.l T2_10.l T3_3.r T4_1.r T5_9.r ([3861416849681947394] ++ tail) = some tail from by
      intro tail
      rfl) suffix10224
  | decide +kernel

theorem ok_root_3_1_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_1.l.v).add T5_9.l.v) T1_9.l T2_10.r T3_3.l T4_1.l T5_9.l suffix10224 = some suffix10270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_1.l.v).add T5_9.l.v) T1_9.l T2_10.r T3_3.l T4_1.l T5_9.l ([0, 2821349870156128238, 3090730322673803054, 3626851359774481750, 3064570758421290774, 3352141595590794750, 3690025122980175030, 2010201199685115902, 2009018641136001022, 3360088664578203510, 2432524337585733486, 3526977100361768598, 2380858676308869118, 0, 2363551469901160446, 1139, 3592650813148872702, 1139, 3327092654172561406, 95, 1139, 1660849731516518278, 1139, 2867387151887769598, 1139, 1139, 1139, 1, 1139, 1, 1139, 95, 1139, 1588915196881784510, 1633916051733114486, 1139, 1139, 3474652131657547774, 2624018069156650998, 2794952579275620350, 3564759643353784150, 1713992238068199422, 1614455808577703934, 2776067136576724990, 1947792652566400870, 3001317735428292606] ++ tail) = some tail from by
      intro tail
      rfl) suffix10270
  | decide +kernel

theorem ok_root_3_1_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_1.l.v).add T5_9.r.v) T1_9.l T2_10.r T3_3.l T4_1.l T5_9.r suffix10270 = some suffix10271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_1.l.v).add T5_9.r.v) T1_9.l T2_10.r T3_3.l T4_1.l T5_9.r ([3464652056600518222] ++ tail) = some tail from by
      intro tail
      rfl) suffix10271
  | decide +kernel

theorem ok_root_3_1_9_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_10.r.l T3_3.l.l T4_1.r.l T5_9.l.l suffix10272 = some suffix10305 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_10.r.l T3_3.l.l T4_1.r.l T5_9.l.l ([0, 1139, 4607927290167367994, 347, 4553347696685487890, 1139, 1139, 483, 1139, 1139, 4291937037361436906, 1139, 17, 1139, 1139, 1139, 1139, 483, 1139, 347, 483, 95, 1139, 95, 483, 1139, 4148736229606694102, 483, 1139, 1139, 1139, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix10305
  | decide +kernel

theorem ok_root_3_1_9_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_10.r.l T3_3.l.l T4_1.r.l T5_9.l.r suffix10305 = some suffix10306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_10.r.l T3_3.l.l T4_1.r.l T5_9.l.r ([4112224085751110758] ++ tail) = some tail from by
      intro tail
      rfl) suffix10306
  | decide +kernel

theorem ok_root_3_1_9_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_10.r.l T3_3.l.l T4_1.r.r T5_9.l.l suffix10306 = some suffix10335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_10.r.l T3_3.l.l T4_1.r.r T5_9.l.l ([0, 347, 483, 347, 347, 483, 483, 347, 483, 17, 1139, 1139, 483, 347, 347, 347, 347, 347, 483, 347, 347, 347, 483, 347, 347, 483, 483, 347, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix10335
  | decide +kernel

theorem ok_root_3_1_9_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_10.r.l T3_3.l.l T4_1.r.r T5_9.l.r suffix10335 = some suffix10336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_10.r.l T3_3.l.l T4_1.r.r T5_9.l.r ([3913634616804497786] ++ tail) = some tail from by
      intro tail
      rfl) suffix10336
  | decide +kernel

theorem ok_root_3_1_9_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_10.r.l T3_3.l.r T4_1.r.l T5_9.l.l suffix10336 = some suffix10369 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_10.r.l T3_3.l.r T4_1.r.l T5_9.l.l ([0, 1139, 1139, 1139, 1139, 1139, 1139, 1139, 1139, 1139, 1139, 1139, 1139, 1139, 1139, 1139, 1139, 95, 1139, 95, 483, 1139, 1139, 95, 1139, 1139, 1139, 483, 1139, 1139, 1139, 1139, 1139] ++ tail) = some tail from by
      intro tail
      rfl) suffix10369
  | decide +kernel

theorem ok_root_3_1_9_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_10.r.l T3_3.l.r T4_1.r.l T5_9.l.r suffix10369 = some suffix10370 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_10.r.l T3_3.l.r T4_1.r.l T5_9.l.r ([4148534658050562930] ++ tail) = some tail from by
      intro tail
      rfl) suffix10370
  | decide +kernel

theorem ok_root_3_1_9_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_10.r.l T3_3.l.r T4_1.r.r T5_9.l.l suffix10370 = some suffix10403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_10.r.l T3_3.l.r T4_1.r.r T5_9.l.l ([0, 483, 483, 483, 483, 1139, 1139, 1139, 1139, 1139, 1139, 1139, 1139, 1139, 1139, 1139, 1139, 95, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix10403
  | decide +kernel

theorem ok_root_3_1_9_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_10.r.l T3_3.l.r T4_1.r.r T5_9.l.r suffix10403 = some suffix10404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_10.r.l T3_3.l.r T4_1.r.r T5_9.l.r ([4210872501347702930] ++ tail) = some tail from by
      intro tail
      rfl) suffix10404
  | decide +kernel

theorem ok_root_3_1_9_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_10.r.r T3_3.l.l T4_1.r.l T5_9.l.l suffix10404 = some suffix10405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_10.r.r T3_3.l.l T4_1.r.l T5_9.l.l ([2233793462192900930] ++ tail) = some tail from by
      intro tail
      rfl) suffix10405
  | decide +kernel

theorem ok_root_3_1_9_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_10.r.r T3_3.l.l T4_1.r.l T5_9.l.r suffix10405 = some suffix10406 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_10.r.r T3_3.l.l T4_1.r.l T5_9.l.r ([3242599027481353210] ++ tail) = some tail from by
      intro tail
      rfl) suffix10406
  | decide +kernel

theorem ok_root_3_1_9_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_10.r.r T3_3.l.l T4_1.r.r T5_9.l.l suffix10406 = some suffix10407 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_10.r.r T3_3.l.l T4_1.r.r T5_9.l.l ([2413936996870309962] ++ tail) = some tail from by
      intro tail
      rfl) suffix10407
  | decide +kernel

theorem ok_root_3_1_9_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_10.r.r T3_3.l.l T4_1.r.r T5_9.l.r suffix10407 = some suffix10408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_10.r.r T3_3.l.l T4_1.r.r T5_9.l.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix10408
  | decide +kernel

theorem ok_root_3_1_9_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_10.r.r T3_3.l.r T4_1.r.l T5_9.l.l suffix10408 = some suffix10409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_10.r.r T3_3.l.r T4_1.r.l T5_9.l.l ([2531031363714722498] ++ tail) = some tail from by
      intro tail
      rfl) suffix10409
  | decide +kernel

theorem ok_root_3_1_9_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_10.r.r T3_3.l.r T4_1.r.l T5_9.l.r suffix10409 = some suffix10410 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_10.r.r T3_3.l.r T4_1.r.l T5_9.l.r ([3517318879402138546] ++ tail) = some tail from by
      intro tail
      rfl) suffix10410
  | decide +kernel

theorem ok_root_3_1_9_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_10.r.r T3_3.l.r T4_1.r.r T5_9.l.l suffix10410 = some suffix10411 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_10.r.r T3_3.l.r T4_1.r.r T5_9.l.l ([2612095607998769002] ++ tail) = some tail from by
      intro tail
      rfl) suffix10411
  | decide +kernel

theorem ok_root_3_1_9_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_10.r.r T3_3.l.r T4_1.r.r T5_9.l.r suffix10411 = some suffix10412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_10.r.r T3_3.l.r T4_1.r.r T5_9.l.r ([3269620625497811130] ++ tail) = some tail from by
      intro tail
      rfl) suffix10412
  | decide +kernel

theorem ok_root_3_1_9_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.r T2_10.r.l T3_3.l.l T4_1.r.l T5_9.l.l suffix10412 = some suffix10445 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.r T2_10.r.l T3_3.l.l T4_1.r.l T5_9.l.l ([0, 95, 483, 95, 347, 95, 483, 95, 95, 1139, 1139, 347, 483, 1139, 1139, 483, 483, 95, 483, 95, 483, 95, 95, 95, 95, 1139, 2597536082930130942, 483, 483, 483, 1139, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix10445
  | decide +kernel

theorem ok_root_3_1_9_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.r T2_10.r.l T3_3.l.l T4_1.r.l T5_9.l.r suffix10445 = some suffix10446 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.r T2_10.r.l T3_3.l.l T4_1.r.l T5_9.l.r ([3960266501008662390] ++ tail) = some tail from by
      intro tail
      rfl) suffix10446
  | decide +kernel

theorem ok_root_3_1_9_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.r T2_10.r.l T3_3.l.l T4_1.r.r T5_9.l.l suffix10446 = some suffix10479 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.r T2_10.r.l T3_3.l.l T4_1.r.r T5_9.l.l ([0, 347, 347, 347, 347, 95, 347, 347, 347, 347, 347, 347, 347, 347, 483, 347, 347, 95, 347, 347, 347, 95, 95, 95, 347, 347, 347, 347, 347, 347, 483, 347, 347] ++ tail) = some tail from by
      intro tail
      rfl) suffix10479
  | decide +kernel

theorem ok_root_3_1_9_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.r T2_10.r.l T3_3.l.l T4_1.r.r T5_9.l.r suffix10479 = some suffix10480 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_9.l.r.v) T1_9.l.r T2_10.r.l T3_3.l.l T4_1.r.r T5_9.l.r ([4044237982471106526] ++ tail) = some tail from by
      intro tail
      rfl) suffix10480
  | decide +kernel

theorem ok_root_3_1_9_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.r T2_10.r.l T3_3.l.r T4_1.r.l T5_9.l.l suffix10480 = some suffix10513 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.l.v) T1_9.l.r T2_10.r.l T3_3.l.r T4_1.r.l T5_9.l.l ([0, 95, 95, 95, 95, 95, 1139, 95, 95, 1139, 1139, 483, 483, 1139, 1139, 483, 483, 95, 95, 95, 95, 95, 95, 95, 95, 1139, 1139, 95, 483, 1139, 1139, 95, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix10513
  | decide +kernel

theorem ok_root_3_1_9_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.r T2_10.r.l T3_3.l.r T4_1.r.l T5_9.l.r suffix10513 = some suffix10514 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_9.l.r.v) T1_9.l.r T2_10.r.l T3_3.l.r T4_1.r.l T5_9.l.r ([3996489275553095254] ++ tail) = some tail from by
      intro tail
      rfl) suffix10514
  | decide +kernel

theorem ok_root_3_1_9_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.r T2_10.r.l T3_3.l.r T4_1.r.r T5_9.l.l suffix10514 = some suffix10547 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_9.l.l.v) T1_9.l.r T2_10.r.l T3_3.l.r T4_1.r.r T5_9.l.l ([0, 95, 95, 95, 483, 95, 95, 95, 483, 483, 483, 483, 483, 483, 483, 483, 483, 95, 95, 95, 95, 95, 95, 95, 95, 95, 483, 483, 483, 95, 483, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix10547
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_10
