import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell09_04.Part003

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_0_0_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_0.l.l T5_0.r.l suffix3808 = some suffix3841 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_0.l.l T5_0.r.l ([0, 23, 23, 2288215635078851814, 23, 23, 23, 1739260265312144790, 23, 23, 23, 2540320457029274586, 23, 23, 23, 1991356291177909414, 23, 663, 23, 2540038879890714190, 663, 1, 23, 1, 1, 663, 23, 2747204359553445142, 23, 663, 23, 1, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix3841
  | decide +kernel

theorem ok_root_9_0_0_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_0.l.l T5_0.r.r suffix3841 = some suffix3874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_0.l.l T5_0.r.r ([0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix3874
  | decide +kernel

theorem ok_root_9_0_0_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_0.l.r T5_0.r.l suffix3874 = some suffix3875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_0.l.r T5_0.r.l ([3134513446831443206] ++ tail) = some tail from by
      intro tail
      rfl) suffix3875
  | decide +kernel

theorem ok_root_9_0_0_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_0.l.r T5_0.r.r suffix3875 = some suffix3908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_0.l.r T5_0.r.r ([0, 1215, 1215, 1215, 1215, 2603089154791776038, 23, 1215, 1215, 23, 23, 1215, 1215, 23, 23, 3386714931944532826, 1215, 3314753687921892622, 1215, 3526326087607065614, 1215, 2810588199951277702, 2838286251335884022, 3269621110550855030, 1215, 3580369240135588842, 23, 3688455588226226954, 1215, 23, 23, 3472282969161677894, 3598752559637994418] ++ tail) = some tail from by
      intro tail
      rfl) suffix3908
  | decide +kernel

theorem ok_root_9_0_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.l.v).add T4_0.l.v).add T5_0.r.v) T1_9.l T2_4.l T3_9.l T4_0.l T5_0.r suffix3176 = some suffix3908 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_4.l T3_9.l T4_0.l T5_0.r suffix3177 = some suffix3908
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3577)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3377)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3277)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3243)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3210)
            · exact ok_root_9_0_0_b1_b0
            · exact ok_root_9_0_0_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3244)
            · exact ok_root_9_0_0_b1_b2
            · exact ok_root_9_0_0_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3343)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3310)
            · exact ok_root_9_0_0_b1_b4
            · exact ok_root_9_0_0_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3344)
            · exact ok_root_9_0_0_b1_b6
            · exact ok_root_9_0_0_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3477)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3443)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3410)
            · exact ok_root_9_0_0_b1_b8
            · exact ok_root_9_0_0_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3444)
            · exact ok_root_9_0_0_b1_b10
            · exact ok_root_9_0_0_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3510)
            · exact ok_root_9_0_0_b1_b12
            · exact ok_root_9_0_0_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3544)
            · exact ok_root_9_0_0_b1_b14
            · exact ok_root_9_0_0_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3710)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3643)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3641)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3608)
            · exact ok_root_9_0_0_b1_b16
            · exact ok_root_9_0_0_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3642)
            · exact ok_root_9_0_0_b1_b18
            · exact ok_root_9_0_0_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3677)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3644)
            · exact ok_root_9_0_0_b1_b20
            · exact ok_root_9_0_0_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3678)
            · exact ok_root_9_0_0_b1_b22
            · exact ok_root_9_0_0_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3808)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3774)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3741)
            · exact ok_root_9_0_0_b1_b24
            · exact ok_root_9_0_0_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3775)
            · exact ok_root_9_0_0_b1_b26
            · exact ok_root_9_0_0_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3874)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3841)
            · exact ok_root_9_0_0_b1_b28
            · exact ok_root_9_0_0_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3875)
            · exact ok_root_9_0_0_b1_b30
            · exact ok_root_9_0_0_b1_b31

theorem ok_root_9_0_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.l.v).add T4_0.r.v).add T5_0.l.v) T1_9.l T2_4.l T3_9.l T4_0.r T5_0.l suffix3908 = some suffix3909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.l.v).add T4_0.r.v).add T5_0.l.v) T1_9.l T2_4.l T3_9.l T4_0.r T5_0.l ([3481290325712677902] ++ tail) = some tail from by
      intro tail
      rfl) suffix3909
  | decide +kernel

theorem ok_root_9_0_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.l.v).add T4_0.r.v).add T5_0.r.v) T1_9.l T2_4.l T3_9.l T4_0.r T5_0.r suffix3909 = some suffix3977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.l.v).add T4_0.r.v).add T5_0.r.v) T1_9.l T2_4.l T3_9.l T4_0.r T5_0.r ([0, 3323664682729458282, 3643420007768164818, 3643419964843731346, 2972384477870541902, 0, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 1215, 1215, 1215, 659, 659, 659, 1215, 659, 1215, 659, 659, 659, 3535333865450203882, 3535333736274962698, 4003707741693159338, 3332672190337395330, 0, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 1215, 659, 1215, 659, 659, 659, 1215, 1215, 1215, 659, 659, 659, 3886614352934488306, 3715477168936221506, 3287635688795307174, 3481465987339918526, 3688455699853138914, 3913635372043311570, 3458772319857634178, 3886613842905955154, 3877606695140694674] ++ tail) = some tail from by
      intro tail
      rfl) suffix3977
  | decide +kernel

theorem ok_root_9_0_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.l.v).add T5_0.l.v) T1_9.l T2_4.l T3_9.r T4_0.l T5_0.l suffix3977 = some suffix3978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.l.v).add T5_0.l.v) T1_9.l T2_4.l T3_9.r T4_0.l T5_0.l ([1893335933293038718] ++ tail) = some tail from by
      intro tail
      rfl) suffix3978
  | decide +kernel

theorem ok_root_9_0_0_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_9.r.l T4_0.l.l T5_0.r.l suffix3979 = some suffix3980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_9.r.l T4_0.l.l T5_0.r.l ([826581295234239622] ++ tail) = some tail from by
      intro tail
      rfl) suffix3980
  | decide +kernel

theorem ok_root_9_0_0_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_9.r.l T4_0.l.l T5_0.r.r suffix3980 = some suffix4013 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_9.r.l T4_0.l.l T5_0.r.r ([0, 7471512263789918, 7743689172954382, 659, 659, 7576885175946518, 7787592412548310, 659, 659, 23, 23, 659, 659, 88632916517440694, 7866765605047422, 659, 659, 7295505015082694, 7611585167953550, 87885841625387006, 34220243179515902, 1, 1, 1, 7435955193286374, 23, 23, 258908372435373950, 23, 1, 23, 7093572337979166, 659] ++ tail) = some tail from by
      intro tail
      rfl) suffix4013
  | decide +kernel

theorem ok_root_9_0_0_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_9.r.l T4_0.l.r T5_0.r.l suffix4013 = some suffix4014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_9.r.l T4_0.l.r T5_0.r.l ([1406895036928830646] ++ tail) = some tail from by
      intro tail
      rfl) suffix4014
  | decide +kernel

theorem ok_root_9_0_0_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_9.r.l T4_0.l.r T5_0.r.r suffix4014 = some suffix4045 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_9.r.l T4_0.l.r T5_0.r.r ([0, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659] ++ tail) = some tail from by
      intro tail
      rfl) suffix4045
  | decide +kernel

theorem ok_root_9_0_0_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_9.r.r T4_0.l.l T5_0.r.l suffix4045 = some suffix4046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_9.r.r T4_0.l.l T5_0.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix4046
  | decide +kernel

theorem ok_root_9_0_0_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_9.r.r T4_0.l.l T5_0.r.r suffix4046 = some suffix4047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_9.r.r T4_0.l.l T5_0.r.r ([7735085875498366] ++ tail) = some tail from by
      intro tail
      rfl) suffix4047
  | decide +kernel

theorem ok_root_9_0_0_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_9.r.r T4_0.l.r T5_0.r.l suffix4047 = some suffix4047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_9.r.r T4_0.l.r T5_0.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4047
  | decide +kernel

theorem ok_root_9_0_0_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_9.r.r T4_0.l.r T5_0.r.r suffix4047 = some suffix4048 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_9.r.r T4_0.l.r T5_0.r.r ([502647568915099086] ++ tail) = some tail from by
      intro tail
      rfl) suffix4048
  | decide +kernel

theorem ok_root_9_0_0_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_9.r.l T4_0.l.l T5_0.r.l suffix4048 = some suffix4049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_9.r.l T4_0.l.l T5_0.r.l ([2825777821494779730] ++ tail) = some tail from by
      intro tail
      rfl) suffix4049
  | decide +kernel

theorem ok_root_9_0_0_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_9.r.l T4_0.l.l T5_0.r.r suffix4049 = some suffix4082 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_9.r.l T4_0.l.l T5_0.r.r ([0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix4082
  | decide +kernel

theorem ok_root_9_0_0_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_9.r.l T4_0.l.r T5_0.r.l suffix4082 = some suffix4083 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_9.r.l T4_0.l.r T5_0.r.l ([1911122092945468274] ++ tail) = some tail from by
      intro tail
      rfl) suffix4083
  | decide +kernel

theorem ok_root_9_0_0_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_9.r.l T4_0.l.r T5_0.r.r suffix4083 = some suffix4116 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_9.r.l T4_0.l.r T5_0.r.r ([0, 659, 659, 659, 659, 659, 659, 659, 659, 23, 23, 659, 659, 659, 23, 659, 659, 659, 23, 659, 659, 659, 659, 659, 659, 23, 23, 659, 659, 23, 23, 659, 659] ++ tail) = some tail from by
      intro tail
      rfl) suffix4116
  | decide +kernel

theorem ok_root_9_0_0_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_9.r.r T4_0.l.l T5_0.r.l suffix4116 = some suffix4117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_9.r.r T4_0.l.l T5_0.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix4117
  | decide +kernel

theorem ok_root_9_0_0_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_9.r.r T4_0.l.l T5_0.r.r suffix4117 = some suffix4118 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_9.r.r T4_0.l.l T5_0.r.r ([2426394701115043838] ++ tail) = some tail from by
      intro tail
      rfl) suffix4118
  | decide +kernel

theorem ok_root_9_0_0_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_9.r.r T4_0.l.r T5_0.r.l suffix4118 = some suffix4119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_9.r.r T4_0.l.r T5_0.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix4119
  | decide +kernel

theorem ok_root_9_0_0_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_9.r.r T4_0.l.r T5_0.r.r suffix4119 = some suffix4120 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_9.r.r T4_0.l.r T5_0.r.r ([3123894782864355074] ++ tail) = some tail from by
      intro tail
      rfl) suffix4120
  | decide +kernel

theorem ok_root_9_0_0_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_9.r.l T4_0.l.l T5_0.r.l suffix4120 = some suffix4121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_9.r.l T4_0.l.l T5_0.r.l ([673010496648744958] ++ tail) = some tail from by
      intro tail
      rfl) suffix4121
  | decide +kernel

theorem ok_root_9_0_0_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_9.r.l T4_0.l.l T5_0.r.r suffix4121 = some suffix4139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_9.r.l T4_0.l.l T5_0.r.r ([0, 1, 1, 1, 664371931688656894, 1, 23, 23, 789989618149969918, 790402292339425278, 1, 1, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4139
  | decide +kernel

theorem ok_root_9_0_0_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_9.r.l T4_0.l.r T5_0.r.l suffix4139 = some suffix4140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_9.r.l T4_0.l.r T5_0.r.l ([1793338328138936318] ++ tail) = some tail from by
      intro tail
      rfl) suffix4140
  | decide +kernel

theorem ok_root_9_0_0_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_9.r.l T4_0.l.r T5_0.r.r suffix4140 = some suffix4163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_9.r.l T4_0.l.r T5_0.r.r ([0, 1, 1253701617384251390, 1829173594732036094, 1865509714511536118, 1, 1, 1442277356857040894, 1496684882439774206, 2144038712219516926, 659, 1, 898251489331142654, 1, 659, 1, 1, 1, 1992053964249505478, 1, 2514053809760640462, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4163
  | decide +kernel

theorem ok_root_9_0_0_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_9.r.r T4_0.l.l T5_0.r.l suffix4163 = some suffix4163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_9.r.r T4_0.l.l T5_0.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4163
  | decide +kernel

theorem ok_root_9_0_0_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_9.r.r T4_0.l.l T5_0.r.r suffix4163 = some suffix4164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_9.r.r T4_0.l.l T5_0.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4164
  | decide +kernel

theorem ok_root_9_0_0_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_9.r.r T4_0.l.r T5_0.r.l suffix4164 = some suffix4164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_9.r.r T4_0.l.r T5_0.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4164
  | decide +kernel

theorem ok_root_9_0_0_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_9.r.r T4_0.l.r T5_0.r.r suffix4164 = some suffix4165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_9.r.r T4_0.l.r T5_0.r.r ([988525774444044286] ++ tail) = some tail from by
      intro tail
      rfl) suffix4165
  | decide +kernel

theorem ok_root_9_0_0_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_9.r.l T4_0.l.l T5_0.r.l suffix4165 = some suffix4166 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_9.r.l T4_0.l.l T5_0.r.l ([1050987460951101438] ++ tail) = some tail from by
      intro tail
      rfl) suffix4166
  | decide +kernel

theorem ok_root_9_0_0_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_9.r.l T4_0.l.l T5_0.r.r suffix4166 = some suffix4198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_9.r.l T4_0.l.l T5_0.r.r ([0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 1, 23, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix4198
  | decide +kernel

theorem ok_root_9_0_0_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_9.r.l T4_0.l.r T5_0.r.l suffix4198 = some suffix4199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_9.r.l T4_0.l.r T5_0.r.l ([2315201885219688446] ++ tail) = some tail from by
      intro tail
      rfl) suffix4199
  | decide +kernel

theorem ok_root_9_0_0_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_9.r.l T4_0.l.r T5_0.r.r suffix4199 = some suffix4232 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_9.r.l T4_0.l.r T5_0.r.r ([0, 1721131303779131390, 23, 2549046062183259958, 659, 1077815700108963838, 659, 659, 659, 23, 23, 2945362597438852422, 659, 23, 23, 2216078876521713462, 659, 2153405890542288894, 2280117103056920166, 2819437275539054302, 2811097785321921894, 1, 1, 1, 2306941063429889718, 23, 23, 3143520466686377462, 3180164161971690710, 1, 23, 2594204783455903742, 2658001846232161862] ++ tail) = some tail from by
      intro tail
      rfl) suffix4232
  | decide +kernel

theorem ok_root_9_0_0_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_9.r.r T4_0.l.l T5_0.r.l suffix4232 = some suffix4233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_9.r.r T4_0.l.l T5_0.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4233
  | decide +kernel

theorem ok_root_9_0_0_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_9.r.r T4_0.l.l T5_0.r.r suffix4233 = some suffix4234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_9.r.r T4_0.l.l T5_0.r.r ([2132939670044438526] ++ tail) = some tail from by
      intro tail
      rfl) suffix4234
  | decide +kernel

theorem ok_root_9_0_0_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_9.r.r T4_0.l.r T5_0.r.l suffix4234 = some suffix4235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_9.r.r T4_0.l.r T5_0.r.l ([1388537702460026846] ++ tail) = some tail from by
      intro tail
      rfl) suffix4235
  | decide +kernel

theorem ok_root_9_0_0_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_9.r.r T4_0.l.r T5_0.r.r suffix4235 = some suffix4251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_9.r.r T4_0.l.r T5_0.r.r ([0, 1, 1, 659, 1, 23, 1487120259081523198, 659, 1, 659, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4251
  | decide +kernel

theorem ok_root_9_0_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.l.v).add T5_0.r.v) T1_9.l T2_4.l T3_9.r T4_0.l T5_0.r suffix3978 = some suffix4251 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_4.l T3_9.r T4_0.l T5_0.r suffix3979 = some suffix4251
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4120)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4048)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4045)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4013)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3980)
            · exact ok_root_9_0_0_b5_b0
            · exact ok_root_9_0_0_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4014)
            · exact ok_root_9_0_0_b5_b2
            · exact ok_root_9_0_0_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4047)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4046)
            · exact ok_root_9_0_0_b5_b4
            · exact ok_root_9_0_0_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4047)
            · exact ok_root_9_0_0_b5_b6
            · exact ok_root_9_0_0_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4116)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4082)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4049)
            · exact ok_root_9_0_0_b5_b8
            · exact ok_root_9_0_0_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4083)
            · exact ok_root_9_0_0_b5_b10
            · exact ok_root_9_0_0_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4118)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4117)
            · exact ok_root_9_0_0_b5_b12
            · exact ok_root_9_0_0_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4119)
            · exact ok_root_9_0_0_b5_b14
            · exact ok_root_9_0_0_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4165)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4163)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4121)
            · exact ok_root_9_0_0_b5_b16
            · exact ok_root_9_0_0_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4140)
            · exact ok_root_9_0_0_b5_b18
            · exact ok_root_9_0_0_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4164)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4163)
            · exact ok_root_9_0_0_b5_b20
            · exact ok_root_9_0_0_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4164)
            · exact ok_root_9_0_0_b5_b22
            · exact ok_root_9_0_0_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4232)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4198)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4166)
            · exact ok_root_9_0_0_b5_b24
            · exact ok_root_9_0_0_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4199)
            · exact ok_root_9_0_0_b5_b26
            · exact ok_root_9_0_0_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4234)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4233)
            · exact ok_root_9_0_0_b5_b28
            · exact ok_root_9_0_0_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4235)
            · exact ok_root_9_0_0_b5_b30
            · exact ok_root_9_0_0_b5_b31

theorem ok_root_9_0_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.r.v).add T5_0.l.v) T1_9.l T2_4.l T3_9.r T4_0.r T5_0.l suffix4251 = some suffix4251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.r.v).add T5_0.l.v) T1_9.l T2_4.l T3_9.r T4_0.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4251
  | decide +kernel

theorem ok_root_9_0_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.r.v).add T5_0.r.v) T1_9.l T2_4.l T3_9.r T4_0.r T5_0.r suffix4251 = some suffix4306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.r.v).add T5_0.r.v) T1_9.l T2_4.l T3_9.r T4_0.r T5_0.r ([0, 2153573812847881526, 0, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 3206580523540381038, 1244994226070941246, 2657818418100980650, 0, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 3787535555556264610, 3731428429553024386, 3243022650076482782, 2928007112376196646, 2108945934879678462, 3215578308767927654, 3688482062026677710, 3895621170841820130, 2891978439206748158, 3742639675299339686] ++ tail) = some tail from by
      intro tail
      rfl) suffix4306
  | decide +kernel

theorem ok_root_9_0_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.l.v).add T4_0.l.v).add T5_0.l.v) T1_9.l T2_4.r T3_9.l T4_0.l T5_0.l suffix4306 = some suffix4307 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.l.v).add T4_0.l.v).add T5_0.l.v) T1_9.l T2_4.r T3_9.l T4_0.l T5_0.l ([3134645043058355382] ++ tail) = some tail from by
      intro tail
      rfl) suffix4307
  | decide +kernel

theorem ok_root_9_0_0_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_0.l.l T5_0.r.l suffix4308 = some suffix4325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_0.l.l T5_0.r.l ([0, 23, 4030730441156367174, 23, 23, 23, 23, 3278866780683294386, 23, 3886614738727790002, 23, 23, 3116719636313315362, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix4325
  | decide +kernel

theorem ok_root_9_0_0_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_0.l.l T5_0.r.r suffix4325 = some suffix4357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_0.l.l T5_0.r.r ([0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 21, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 21, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix4357
  | decide +kernel

theorem ok_root_9_0_0_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_0.l.r T5_0.r.l suffix4357 = some suffix4358 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_0.l.r T5_0.r.l ([3724485048807425898] ++ tail) = some tail from by
      intro tail
      rfl) suffix4358
  | decide +kernel

theorem ok_root_9_0_0_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_0.l.r T5_0.r.r suffix4358 = some suffix4359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_0.l.r T5_0.r.r ([4607339281435337726] ++ tail) = some tail from by
      intro tail
      rfl) suffix4359
  | decide +kernel

theorem ok_root_9_0_0_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_0.l.l T5_0.r.l suffix4359 = some suffix4382 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_0.l.l T5_0.r.l ([0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix4382
  | decide +kernel

theorem ok_root_9_0_0_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_0.l.l T5_0.r.r suffix4382 = some suffix4415 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_0.l.l T5_0.r.r ([0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix4415
  | decide +kernel

theorem ok_root_9_0_0_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_0.l.r T5_0.r.l suffix4415 = some suffix4416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_0.l.r T5_0.r.l ([3162019085838887226] ++ tail) = some tail from by
      intro tail
      rfl) suffix4416
  | decide +kernel

theorem ok_root_9_0_0_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_0.l.r T5_0.r.r suffix4416 = some suffix4448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_0.l.r T5_0.r.r ([0, 23, 23, 21, 1215, 23, 23, 659, 659, 23, 23, 21, 23, 23, 21, 21, 23, 23, 3895621715079841578, 1215, 23, 23, 3616398924121933898, 23, 23, 23, 21, 21, 23, 23, 21, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix4448
  | decide +kernel

theorem ok_root_9_0_0_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_0.l.l T5_0.r.l suffix4448 = some suffix4449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_0.l.l T5_0.r.l ([3671022222798722354] ++ tail) = some tail from by
      intro tail
      rfl) suffix4449
  | decide +kernel

theorem ok_root_9_0_0_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_0.l.l T5_0.r.r suffix4449 = some suffix4450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_0.l.l T5_0.r.r ([4608433561249009670] ++ tail) = some tail from by
      intro tail
      rfl) suffix4450
  | decide +kernel

theorem ok_root_9_0_0_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_0.l.r T5_0.r.l suffix4450 = some suffix4450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_0.l.r T5_0.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4450
  | decide +kernel

theorem ok_root_9_0_0_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_0.l.r T5_0.r.r suffix4450 = some suffix4451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_0.l.r T5_0.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix4451
  | decide +kernel

theorem ok_root_9_0_0_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_0.l.l T5_0.r.l suffix4451 = some suffix4452 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_0.l.l T5_0.r.l ([2766673634074630114] ++ tail) = some tail from by
      intro tail
      rfl) suffix4452
  | decide +kernel

theorem ok_root_9_0_0_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_0.l.l T5_0.r.r suffix4452 = some suffix4453 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_0.l.l T5_0.r.r ([4608568323598829846] ++ tail) = some tail from by
      intro tail
      rfl) suffix4453
  | decide +kernel

theorem ok_root_9_0_0_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_0.l.r T5_0.r.l suffix4453 = some suffix4454 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_0.l.r T5_0.r.l ([3481774461813979058] ++ tail) = some tail from by
      intro tail
      rfl) suffix4454
  | decide +kernel

theorem ok_root_9_0_0_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_0.l.r T5_0.r.r suffix4454 = some suffix4455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_0.l.r T5_0.r.r ([4607787778148856718] ++ tail) = some tail from by
      intro tail
      rfl) suffix4455
  | decide +kernel

theorem ok_root_9_0_0_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_0.l.l T5_0.r.l suffix4455 = some suffix4474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_0.l.l T5_0.r.l ([0, 663, 23, 17, 23, 23, 17, 23, 17, 23, 23, 663, 663, 663, 23, 663, 663, 23, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4474
  | decide +kernel

theorem ok_root_9_0_0_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_0.l.l T5_0.r.r suffix4474 = some suffix4507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_0.l.l T5_0.r.r ([0, 23, 23, 4309952250485786138, 23, 23, 23, 23, 23, 23, 23, 4535132223105426514, 4607866206511014638, 23, 23, 23, 23, 663, 23, 663, 663, 23, 23, 23, 23, 663, 663, 17, 4607637414160155954, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix4507
  | decide +kernel

theorem ok_root_9_0_0_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_0.l.r T5_0.r.l suffix4507 = some suffix4508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_0.l.r T5_0.r.l ([3616398139195074962] ++ tail) = some tail from by
      intro tail
      rfl) suffix4508
  | decide +kernel

theorem ok_root_9_0_0_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_0.l.r T5_0.r.r suffix4508 = some suffix4509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_0.l.r T5_0.r.r ([4345980558280665090] ++ tail) = some tail from by
      intro tail
      rfl) suffix4509
  | decide +kernel

theorem ok_root_9_0_0_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_0.l.l T5_0.r.l suffix4509 = some suffix4510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_0.l.l T5_0.r.l ([2846283369772584470] ++ tail) = some tail from by
      intro tail
      rfl) suffix4510
  | decide +kernel

theorem ok_root_9_0_0_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_0.l.l T5_0.r.r suffix4510 = some suffix4543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_0.l.l T5_0.r.r ([0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix4543
  | decide +kernel

theorem ok_root_9_0_0_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_0.l.r T5_0.r.l suffix4543 = some suffix4544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_0.l.r T5_0.r.l ([3422743633812204402] ++ tail) = some tail from by
      intro tail
      rfl) suffix4544
  | decide +kernel

theorem ok_root_9_0_0_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_0.l.r T5_0.r.r suffix4544 = some suffix4577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_0.l.r T5_0.r.r ([0, 23, 23, 3850585354530031810, 1215, 23, 23, 3643419990395546082, 23, 23, 23, 21, 21, 23, 23, 3877607085044279410, 23, 23, 23, 3832570707498990090, 4255908557851163026, 23, 23, 3670441249611569946, 23, 23, 23, 17, 4436052482716104762, 23, 23, 3841577966640191994, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix4577
  | decide +kernel

theorem ok_root_9_0_0_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.r T3_9.l.l T4_0.l.l T5_0.r.l suffix4577 = some suffix4578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.r T3_9.l.l T4_0.l.l T5_0.r.l ([3769520542825777226] ++ tail) = some tail from by
      intro tail
      rfl) suffix4578
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_04
