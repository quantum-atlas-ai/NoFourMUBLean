import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell08_11.Part004

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_5_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_11.v).add T3_10.v).add T4_5.v).add T5_6.v) T1_8 T2_11 T3_10 T4_5 T5_6 suffix886 = some suffix6848 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_11 T3_10 T4_5 T5_6 suffix887 = some suffix6848
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3391)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3086)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2586)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1491)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix981)
            · exact ok_root_10_5_6_b0
            · exact ok_root_10_5_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1613)
            · exact ok_root_10_5_6_b2
            · exact ok_root_10_5_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2712)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2591)
            · exact ok_root_10_5_6_b4
            · exact ok_root_10_5_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2721)
            · exact ok_root_10_5_6_b6
            · exact ok_root_10_5_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3308)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3119)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3087)
            · exact ok_root_10_5_6_b8
            · exact ok_root_10_5_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3122)
            · exact ok_root_10_5_6_b10
            · exact ok_root_10_5_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3308)
            · exact ok_root_10_5_6_b12
            · exact ok_root_10_5_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3312)
            · exact ok_root_10_5_6_b14
            · exact ok_root_10_5_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6203)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5311)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4286)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3493)
            · exact ok_root_10_5_6_b16
            · exact ok_root_10_5_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4365)
            · exact ok_root_10_5_6_b18
            · exact ok_root_10_5_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5678)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5321)
            · exact ok_root_10_5_6_b20
            · exact ok_root_10_5_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5688)
            · exact ok_root_10_5_6_b22
            · exact ok_root_10_5_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6614)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6338)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6204)
            · exact ok_root_10_5_6_b24
            · exact ok_root_10_5_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6339)
            · exact ok_root_10_5_6_b26
            · exact ok_root_10_5_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6690)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6615)
            · exact ok_root_10_5_6_b28
            · exact ok_root_10_5_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6691)
            · exact ok_root_10_5_6_b30
            · exact ok_root_10_5_6_b31

theorem ok_root_10_5_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_7.l.v) T1_8.l T2_11.l T3_10.l T4_5.l T5_7.l suffix6849 = some suffix6948 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_7.l.v) T1_8.l T2_11.l T3_10.l T4_5.l T5_7.l ([0, 3643701905030387386, 3554122201269540794, 2549045274639595650, 3680720227512882586, 529079884271793246, 3625405945619887978, 3643798438430120010, 3499304855388854698, 2377908183480313858, 0, 887, 415, 887, 887, 415, 887, 887, 887, 887, 887, 2675145260300942366, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 2332871860662995666, 3959156626904061010, 0, 3968871197856241522, 415, 3869655520717576266, 887, 3779161333228902594, 415, 887, 1027, 1027, 3986982310388963162, 887, 887, 1027, 3968805244346832794, 3905543606085097562, 3932824808617678786, 3869567576992389234, 887, 3779038196550080786, 887, 3761138112806263082, 13, 727, 3995919158087784322, 1027, 3950588570258904962, 887, 1027, 3589904827980716002, 2323945162492240598, 0, 887, 887, 415, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 1027, 887, 887, 887, 887, 887, 887, 2152728395535882530] ++ tail) = some tail from by
      intro tail
      rfl) suffix6948
  | decide +kernel

theorem ok_root_10_5_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_7.r.v) T1_8.l T2_11.l T3_10.l T4_5.l T5_7.r suffix6948 = some suffix6949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_7.r.v) T1_8.l T2_11.l T3_10.l T4_5.l T5_7.r ([2017620836026800450] ++ tail) = some tail from by
      intro tail
      rfl) suffix6949
  | decide +kernel

theorem ok_root_10_5_7_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.l T2_11.l.l T3_10.l.l T4_5.r.l T5_7.l.l suffix6950 = some suffix6951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.l T2_11.l.l T3_10.l.l T4_5.r.l T5_7.l.l ([3491436620740040818] ++ tail) = some tail from by
      intro tail
      rfl) suffix6951
  | decide +kernel

theorem ok_root_10_5_7_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.l T2_11.l.l T3_10.l.l T4_5.r.l T5_7.l.r suffix6951 = some suffix6951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.l T2_11.l.l T3_10.l.l T4_5.r.l T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6951
  | decide +kernel

theorem ok_root_10_5_7_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.l T2_11.l.l T3_10.l.l T4_5.r.r T5_7.l.l suffix6951 = some suffix6952 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.l T2_11.l.l T3_10.l.l T4_5.r.r T5_7.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix6952
  | decide +kernel

theorem ok_root_10_5_7_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.l T2_11.l.l T3_10.l.l T4_5.r.r T5_7.l.r suffix6952 = some suffix6952 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.l T2_11.l.l T3_10.l.l T4_5.r.r T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6952
  | decide +kernel

theorem ok_root_10_5_7_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.l T2_11.l.l T3_10.l.r T4_5.r.l T5_7.l.l suffix6952 = some suffix6959 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.l T2_11.l.l T3_10.l.r T4_5.r.l T5_7.l.l ([0, 415, 415, 415, 415, 415, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix6959
  | decide +kernel

theorem ok_root_10_5_7_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.l T2_11.l.l T3_10.l.r T4_5.r.l T5_7.l.r suffix6959 = some suffix6959 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.l T2_11.l.l T3_10.l.r T4_5.r.l T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6959
  | decide +kernel

theorem ok_root_10_5_7_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.l T2_11.l.l T3_10.l.r T4_5.r.r T5_7.l.l suffix6959 = some suffix6965 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.l T2_11.l.l T3_10.l.r T4_5.r.r T5_7.l.l ([0, 415, 415, 415, 415, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix6965
  | decide +kernel

theorem ok_root_10_5_7_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.l T2_11.l.l T3_10.l.r T4_5.r.r T5_7.l.r suffix6965 = some suffix6965 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.l T2_11.l.l T3_10.l.r T4_5.r.r T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6965
  | decide +kernel

theorem ok_root_10_5_7_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.l T2_11.l.r T3_10.l.l T4_5.r.l T5_7.l.l suffix6965 = some suffix6984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.l T2_11.l.r T3_10.l.l T4_5.r.l T5_7.l.l ([0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix6984
  | decide +kernel

theorem ok_root_10_5_7_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.l T2_11.l.r T3_10.l.l T4_5.r.l T5_7.l.r suffix6984 = some suffix6985 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.l T2_11.l.r T3_10.l.l T4_5.r.l T5_7.l.r ([3464503052608739330] ++ tail) = some tail from by
      intro tail
      rfl) suffix6985
  | decide +kernel

theorem ok_root_10_5_7_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.l T2_11.l.r T3_10.l.l T4_5.r.r T5_7.l.l suffix6985 = some suffix6998 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.l T2_11.l.r T3_10.l.l T4_5.r.r T5_7.l.l ([0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix6998
  | decide +kernel

theorem ok_root_10_5_7_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.l T2_11.l.r T3_10.l.l T4_5.r.r T5_7.l.r suffix6998 = some suffix6999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.l T2_11.l.r T3_10.l.l T4_5.r.r T5_7.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix6999
  | decide +kernel

theorem ok_root_10_5_7_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.l T2_11.l.r T3_10.l.r T4_5.r.l T5_7.l.l suffix6999 = some suffix7016 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.l T2_11.l.r T3_10.l.r T4_5.r.l T5_7.l.l ([0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix7016
  | decide +kernel

theorem ok_root_10_5_7_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.l T2_11.l.r T3_10.l.r T4_5.r.l T5_7.l.r suffix7016 = some suffix7017 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.l T2_11.l.r T3_10.l.r T4_5.r.l T5_7.l.r ([2459421985730468226] ++ tail) = some tail from by
      intro tail
      rfl) suffix7017
  | decide +kernel

theorem ok_root_10_5_7_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.l T2_11.l.r T3_10.l.r T4_5.r.r T5_7.l.l suffix7017 = some suffix7038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.l T2_11.l.r T3_10.l.r T4_5.r.r T5_7.l.l ([0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix7038
  | decide +kernel

theorem ok_root_10_5_7_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.l T2_11.l.r T3_10.l.r T4_5.r.r T5_7.l.r suffix7038 = some suffix7039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.l T2_11.l.r T3_10.l.r T4_5.r.r T5_7.l.r ([605961048704699038] ++ tail) = some tail from by
      intro tail
      rfl) suffix7039
  | decide +kernel

theorem ok_root_10_5_7_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.r T2_11.l.l T3_10.l.l T4_5.r.l T5_7.l.l suffix7039 = some suffix7040 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.r T2_11.l.l T3_10.l.l T4_5.r.l T5_7.l.l ([3554183584724031746] ++ tail) = some tail from by
      intro tail
      rfl) suffix7040
  | decide +kernel

theorem ok_root_10_5_7_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.r T2_11.l.l T3_10.l.l T4_5.r.l T5_7.l.r suffix7040 = some suffix7041 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.r T2_11.l.l T3_10.l.l T4_5.r.l T5_7.l.r ([3459220887419492858] ++ tail) = some tail from by
      intro tail
      rfl) suffix7041
  | decide +kernel

theorem ok_root_10_5_7_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.r T2_11.l.l T3_10.l.l T4_5.r.r T5_7.l.l suffix7041 = some suffix7042 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.r T2_11.l.l T3_10.l.l T4_5.r.r T5_7.l.l ([3491506813206010250] ++ tail) = some tail from by
      intro tail
      rfl) suffix7042
  | decide +kernel

theorem ok_root_10_5_7_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.r T2_11.l.l T3_10.l.l T4_5.r.r T5_7.l.r suffix7042 = some suffix7043 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.r T2_11.l.l T3_10.l.l T4_5.r.r T5_7.l.r ([3414571768684223026] ++ tail) = some tail from by
      intro tail
      rfl) suffix7043
  | decide +kernel

theorem ok_root_10_5_7_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.r T2_11.l.l T3_10.l.r T4_5.r.l T5_7.l.l suffix7043 = some suffix7074 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.r T2_11.l.l T3_10.l.r T4_5.r.l T5_7.l.l ([0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 887, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix7074
  | decide +kernel

theorem ok_root_10_5_7_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.r T2_11.l.l T3_10.l.r T4_5.r.l T5_7.l.r suffix7074 = some suffix7075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.r T2_11.l.l T3_10.l.r T4_5.r.l T5_7.l.r ([2449965356535307266] ++ tail) = some tail from by
      intro tail
      rfl) suffix7075
  | decide +kernel

theorem ok_root_10_5_7_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.r T2_11.l.l T3_10.l.r T4_5.r.r T5_7.l.l suffix7075 = some suffix7102 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.r T2_11.l.l T3_10.l.r T4_5.r.r T5_7.l.l ([0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix7102
  | decide +kernel

theorem ok_root_10_5_7_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.r T2_11.l.l T3_10.l.r T4_5.r.r T5_7.l.r suffix7102 = some suffix7103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.r T2_11.l.l T3_10.l.r T4_5.r.r T5_7.l.r ([2621101996438248854] ++ tail) = some tail from by
      intro tail
      rfl) suffix7103
  | decide +kernel

theorem ok_root_10_5_7_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.r T2_11.l.r T3_10.l.l T4_5.r.l T5_7.l.l suffix7103 = some suffix7136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.r T2_11.l.r T3_10.l.l T4_5.r.l T5_7.l.l ([0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 727, 415, 415, 415, 415, 415, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix7136
  | decide +kernel

theorem ok_root_10_5_7_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.r T2_11.l.r T3_10.l.l T4_5.r.l T5_7.l.r suffix7136 = some suffix7137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.r T2_11.l.r T3_10.l.l T4_5.r.l T5_7.l.r ([3518242834526247058] ++ tail) = some tail from by
      intro tail
      rfl) suffix7137
  | decide +kernel

theorem ok_root_10_5_7_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.r T2_11.l.r T3_10.l.l T4_5.r.r T5_7.l.l suffix7137 = some suffix7169 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.r T2_11.l.r T3_10.l.l T4_5.r.r T5_7.l.l ([0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix7169
  | decide +kernel

theorem ok_root_10_5_7_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.r T2_11.l.r T3_10.l.l T4_5.r.r T5_7.l.r suffix7169 = some suffix7170 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.r T2_11.l.r T3_10.l.l T4_5.r.r T5_7.l.r ([3460008111484442906] ++ tail) = some tail from by
      intro tail
      rfl) suffix7170
  | decide +kernel

theorem ok_root_10_5_7_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.r T2_11.l.r T3_10.l.r T4_5.r.l T5_7.l.l suffix7170 = some suffix7203 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.r T2_11.l.r T3_10.l.r T4_5.r.l T5_7.l.l ([0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix7203
  | decide +kernel

theorem ok_root_10_5_7_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.r T2_11.l.r T3_10.l.r T4_5.r.l T5_7.l.r suffix7203 = some suffix7222 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.r T2_11.l.r T3_10.l.r T4_5.r.l T5_7.l.r ([0, 415, 415, 415, 415, 415, 887, 415, 415, 415, 887, 415, 1027, 3278628031308168010, 415, 415, 887, 415, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix7222
  | decide +kernel

theorem ok_root_10_5_7_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.r T2_11.l.r T3_10.l.r T4_5.r.r T5_7.l.l suffix7222 = some suffix7255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.r T2_11.l.r T3_10.l.r T4_5.r.r T5_7.l.l ([0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix7255
  | decide +kernel

theorem ok_root_10_5_7_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.r T2_11.l.r T3_10.l.r T4_5.r.r T5_7.l.r suffix7255 = some suffix7275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.r T2_11.l.r T3_10.l.r T4_5.r.r T5_7.l.r ([0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix7275
  | decide +kernel

theorem ok_root_10_5_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_7.l.v) T1_8.l T2_11.l T3_10.l T4_5.r T5_7.l suffix6949 = some suffix7275 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.l T2_11.l T3_10.l T4_5.r T5_7.l suffix6950 = some suffix7275
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7039)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6965)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6952)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6951)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6951)
            · exact ok_root_10_5_7_b2_b0
            · exact ok_root_10_5_7_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6952)
            · exact ok_root_10_5_7_b2_b2
            · exact ok_root_10_5_7_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6959)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6959)
            · exact ok_root_10_5_7_b2_b4
            · exact ok_root_10_5_7_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6965)
            · exact ok_root_10_5_7_b2_b6
            · exact ok_root_10_5_7_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6999)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6985)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6984)
            · exact ok_root_10_5_7_b2_b8
            · exact ok_root_10_5_7_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6998)
            · exact ok_root_10_5_7_b2_b10
            · exact ok_root_10_5_7_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7017)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7016)
            · exact ok_root_10_5_7_b2_b12
            · exact ok_root_10_5_7_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7038)
            · exact ok_root_10_5_7_b2_b14
            · exact ok_root_10_5_7_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7103)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7043)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7041)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7040)
            · exact ok_root_10_5_7_b2_b16
            · exact ok_root_10_5_7_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7042)
            · exact ok_root_10_5_7_b2_b18
            · exact ok_root_10_5_7_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7075)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7074)
            · exact ok_root_10_5_7_b2_b20
            · exact ok_root_10_5_7_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7102)
            · exact ok_root_10_5_7_b2_b22
            · exact ok_root_10_5_7_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7170)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7137)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7136)
            · exact ok_root_10_5_7_b2_b24
            · exact ok_root_10_5_7_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7169)
            · exact ok_root_10_5_7_b2_b26
            · exact ok_root_10_5_7_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7222)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7203)
            · exact ok_root_10_5_7_b2_b28
            · exact ok_root_10_5_7_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7255)
            · exact ok_root_10_5_7_b2_b30
            · exact ok_root_10_5_7_b2_b31

theorem ok_root_10_5_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_7.r.v) T1_8.l T2_11.l T3_10.l T4_5.r T5_7.r suffix7275 = some suffix7276 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_7.r.v) T1_8.l T2_11.l T3_10.l T4_5.r T5_7.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7276
  | decide +kernel

theorem ok_root_10_5_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_7.l.v) T1_8.l T2_11.l T3_10.r T4_5.l T5_7.l suffix7276 = some suffix7291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_7.l.v) T1_8.l T2_11.l T3_10.r T4_5.l T5_7.l ([0, 536400643144682202, 5702363528115426, 0, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 5257705529805450] ++ tail) = some tail from by
      intro tail
      rfl) suffix7291
  | decide +kernel

theorem ok_root_10_5_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_7.r.v) T1_8.l T2_11.l T3_10.r T4_5.l T5_7.r suffix7291 = some suffix7291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_7.r.v) T1_8.l T2_11.l T3_10.r T4_5.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7291
  | decide +kernel

theorem ok_root_10_5_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.r.v).add T5_7.l.v) T1_8.l T2_11.l T3_10.r T4_5.r T5_7.l suffix7291 = some suffix7421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.r.v).add T5_7.l.v) T1_8.l T2_11.l T3_10.r T4_5.r T5_7.l ([0, 491971293821184954, 546413925602840086, 0, 415, 415, 887, 415, 0, 415, 415, 415, 415, 415, 415, 0, 415, 415, 887, 415, 415, 887, 887, 415, 415, 887, 887, 635136572570136134, 0, 415, 415, 415, 415, 415, 415, 415, 779, 415, 415, 415, 415, 415, 415, 415, 626383888782266366, 6447956278049770, 240968975901080734, 0, 415, 415, 415, 415, 887, 415, 415, 887, 415, 415, 887, 415, 415, 415, 887, 415, 415, 887, 887, 415, 415, 887, 887, 415, 415, 887, 887, 415, 415, 0, 415, 887, 415, 887, 415, 887, 0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 7090465782069666, 7362586211007210, 6738467551149062] ++ tail) = some tail from by
      intro tail
      rfl) suffix7421
  | decide +kernel

theorem ok_root_10_5_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.r.v).add T5_7.r.v) T1_8.l T2_11.l T3_10.r T4_5.r T5_7.r suffix7421 = some suffix7422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.r.v).add T5_7.r.v) T1_8.l T2_11.l T3_10.r T4_5.r T5_7.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7422
  | decide +kernel

theorem ok_root_10_5_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_7.l.v) T1_8.l T2_11.r T3_10.l T4_5.l T5_7.l suffix7422 = some suffix7457 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_7.l.v) T1_8.l T2_11.r T3_10.l T4_5.l T5_7.l ([0, 3852429179970654910, 2200126966434430982, 3825064611947180462, 0, 1027, 1027, 1027, 1027, 1027, 1027, 1027, 1027, 0, 1027, 2109588548995833862, 0, 887, 887, 887, 887, 1027, 1027, 887, 1027, 887, 1027, 887, 887, 1027, 1027, 887, 1027, 1405773994460963970, 2029816479622651910] ++ tail) = some tail from by
      intro tail
      rfl) suffix7457
  | decide +kernel

theorem ok_root_10_5_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_7.r.v) T1_8.l T2_11.r T3_10.l T4_5.l T5_7.r suffix7457 = some suffix7458 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_7.r.v) T1_8.l T2_11.r T3_10.l T4_5.l T5_7.r ([392877494297249698] ++ tail) = some tail from by
      intro tail
      rfl) suffix7458
  | decide +kernel

theorem ok_root_10_5_7_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.l T2_11.r.l T3_10.l.l T4_5.r.l T5_7.l.l suffix7459 = some suffix7460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.l T2_11.r.l T3_10.l.l T4_5.r.l T5_7.l.l ([3717505539500938434] ++ tail) = some tail from by
      intro tail
      rfl) suffix7460
  | decide +kernel

theorem ok_root_10_5_7_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.l T2_11.r.l T3_10.l.l T4_5.r.l T5_7.l.r suffix7460 = some suffix7461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.l T2_11.r.l T3_10.l.l T4_5.r.l T5_7.l.r ([3491938298438358658] ++ tail) = some tail from by
      intro tail
      rfl) suffix7461
  | decide +kernel

theorem ok_root_10_5_7_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.l T2_11.r.l T3_10.l.l T4_5.r.r T5_7.l.l suffix7461 = some suffix7462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.l T2_11.r.l T3_10.l.l T4_5.r.r T5_7.l.l ([3618575597644551730] ++ tail) = some tail from by
      intro tail
      rfl) suffix7462
  | decide +kernel

theorem ok_root_10_5_7_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.l T2_11.r.l T3_10.l.l T4_5.r.r T5_7.l.r suffix7462 = some suffix7463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.l T2_11.r.l T3_10.l.l T4_5.r.r T5_7.l.r ([3442592010249181034] ++ tail) = some tail from by
      intro tail
      rfl) suffix7463
  | decide +kernel

theorem ok_root_10_5_7_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.l T2_11.r.l T3_10.l.r T4_5.r.l T5_7.l.l suffix7463 = some suffix7472 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.l T2_11.r.l T3_10.l.r T4_5.r.l T5_7.l.l ([0, 415, 415, 415, 887, 415, 415, 415, 887] ++ tail) = some tail from by
      intro tail
      rfl) suffix7472
  | decide +kernel

theorem ok_root_10_5_7_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.l T2_11.r.l T3_10.l.r T4_5.r.l T5_7.l.r suffix7472 = some suffix7473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.l T2_11.r.l T3_10.l.r T4_5.r.l T5_7.l.r ([1893002780872848754] ++ tail) = some tail from by
      intro tail
      rfl) suffix7473
  | decide +kernel

theorem ok_root_10_5_7_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.l T2_11.r.l T3_10.l.r T4_5.r.r T5_7.l.l suffix7473 = some suffix7491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.l T2_11.r.l T3_10.l.r T4_5.r.r T5_7.l.l ([0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix7491
  | decide +kernel

theorem ok_root_10_5_7_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.l T2_11.r.l T3_10.l.r T4_5.r.r T5_7.l.r suffix7491 = some suffix7492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.l T2_11.r.l T3_10.l.r T4_5.r.r T5_7.l.r ([7801159205136542] ++ tail) = some tail from by
      intro tail
      rfl) suffix7492
  | decide +kernel

theorem ok_root_10_5_7_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.l T2_11.r.r T3_10.l.l T4_5.r.l T5_7.l.l suffix7492 = some suffix7492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.l T2_11.r.r T3_10.l.l T4_5.r.l T5_7.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7492
  | decide +kernel

theorem ok_root_10_5_7_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.l T2_11.r.r T3_10.l.l T4_5.r.l T5_7.l.r suffix7492 = some suffix7492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.l T2_11.r.r T3_10.l.l T4_5.r.l T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7492
  | decide +kernel

theorem ok_root_10_5_7_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.l T2_11.r.r T3_10.l.l T4_5.r.r T5_7.l.l suffix7492 = some suffix7493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.l T2_11.r.r T3_10.l.l T4_5.r.r T5_7.l.l ([3745248545104466942] ++ tail) = some tail from by
      intro tail
      rfl) suffix7493
  | decide +kernel

theorem ok_root_10_5_7_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.l T2_11.r.r T3_10.l.l T4_5.r.r T5_7.l.r suffix7493 = some suffix7493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.l T2_11.r.r T3_10.l.l T4_5.r.r T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7493
  | decide +kernel

theorem ok_root_10_5_7_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.l T2_11.r.r T3_10.l.r T4_5.r.l T5_7.l.l suffix7493 = some suffix7493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.l T2_11.r.r T3_10.l.r T4_5.r.l T5_7.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7493
  | decide +kernel

theorem ok_root_10_5_7_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.l T2_11.r.r T3_10.l.r T4_5.r.l T5_7.l.r suffix7493 = some suffix7493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.l T2_11.r.r T3_10.l.r T4_5.r.l T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7493
  | decide +kernel

theorem ok_root_10_5_7_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.l T2_11.r.r T3_10.l.r T4_5.r.r T5_7.l.l suffix7493 = some suffix7494 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.l T2_11.r.r T3_10.l.r T4_5.r.r T5_7.l.l ([2283254450544832518] ++ tail) = some tail from by
      intro tail
      rfl) suffix7494
  | decide +kernel

theorem ok_root_10_5_7_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.l T2_11.r.r T3_10.l.r T4_5.r.r T5_7.l.r suffix7494 = some suffix7495 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.l T2_11.r.r T3_10.l.r T4_5.r.r T5_7.l.r ([1444819849695302542] ++ tail) = some tail from by
      intro tail
      rfl) suffix7495
  | decide +kernel

theorem ok_root_10_5_7_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.r T2_11.r.l T3_10.l.l T4_5.r.l T5_7.l.l suffix7495 = some suffix7527 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.r T2_11.r.l T3_10.l.l T4_5.r.l T5_7.l.l ([0, 1027, 1027, 415, 415, 415, 1027, 415, 415, 1027, 1027, 1027, 1027, 1027, 415, 1027, 727, 727, 415, 415, 727, 727, 415, 415, 1027, 1027, 1027, 1027, 1027, 1027, 1027, 727] ++ tail) = some tail from by
      intro tail
      rfl) suffix7527
  | decide +kernel

theorem ok_root_10_5_7_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.r T2_11.r.l T3_10.l.l T4_5.r.l T5_7.l.r suffix7527 = some suffix7542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.r T2_11.r.l T3_10.l.l T4_5.r.l T5_7.l.r ([0, 5, 1027, 415, 1027, 4005005496376366954, 3959995871185082266, 1027, 3842493151264643186, 415, 3815524304246806690, 13, 1027, 1027, 1027] ++ tail) = some tail from by
      intro tail
      rfl) suffix7542
  | decide +kernel

theorem ok_root_10_5_7_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.r T2_11.r.l T3_10.l.l T4_5.r.r T5_7.l.l suffix7542 = some suffix7575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.r T2_11.r.l T3_10.l.l T4_5.r.r T5_7.l.l ([0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 1027, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 1027, 1027, 415, 415, 415, 415, 415, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix7575
  | decide +kernel

theorem ok_root_10_5_7_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.r T2_11.r.l T3_10.l.l T4_5.r.r T5_7.l.r suffix7575 = some suffix7596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.r T2_11.r.l T3_10.l.l T4_5.r.r T5_7.l.r ([0, 415, 415, 415, 415, 415, 415, 415, 5, 415, 415, 415, 415, 415, 4023310251594880754, 3960066214134290314, 5, 415, 3869915065423501258, 415, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix7596
  | decide +kernel

theorem ok_root_10_5_7_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.r T2_11.r.l T3_10.l.r T4_5.r.l T5_7.l.l suffix7596 = some suffix7629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.r T2_11.r.l T3_10.l.r T4_5.r.l T5_7.l.l ([0, 415, 415, 415, 415, 415, 887, 415, 415, 1027, 1027, 415, 415, 887, 887, 415, 415, 415, 887, 415, 415, 887, 887, 415, 415, 1027, 1027, 415, 415, 887, 887, 415, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix7629
  | decide +kernel

theorem ok_root_10_5_7_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.r T2_11.r.l T3_10.l.r T4_5.r.l T5_7.l.r suffix7629 = some suffix7650 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.r T2_11.r.l T3_10.l.r T4_5.r.l T5_7.l.r ([0, 1027, 415, 887, 415, 1027, 1027, 1027, 1027, 415, 1027, 887, 1027, 415, 1027, 1027, 1027, 1027, 1027, 1027, 1027] ++ tail) = some tail from by
      intro tail
      rfl) suffix7650
  | decide +kernel

theorem ok_root_10_5_7_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.r T2_11.r.l T3_10.l.r T4_5.r.r T5_7.l.l suffix7650 = some suffix7683 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.r T2_11.r.l T3_10.l.r T4_5.r.r T5_7.l.l ([0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix7683
  | decide +kernel

theorem ok_root_10_5_7_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.r T2_11.r.l T3_10.l.r T4_5.r.r T5_7.l.r suffix7683 = some suffix7708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.r T2_11.r.l T3_10.l.r T4_5.r.r T5_7.l.r ([0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix7708
  | decide +kernel

theorem ok_root_10_5_7_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.r T2_11.r.r T3_10.l.l T4_5.r.l T5_7.l.l suffix7708 = some suffix7709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.r T2_11.r.r T3_10.l.l T4_5.r.l T5_7.l.l ([3889328866418012710] ++ tail) = some tail from by
      intro tail
      rfl) suffix7709
  | decide +kernel

theorem ok_root_10_5_7_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.r T2_11.r.r T3_10.l.l T4_5.r.l T5_7.l.r suffix7709 = some suffix7711 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.r T2_11.r.r T3_10.l.l T4_5.r.l T5_7.l.r ([0, 1027] ++ tail) = some tail from by
      intro tail
      rfl) suffix7711
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_11
