import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_07.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_10_3_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.r T3_10.r.r T4_10.l.r T5_3.l.r suffix4023 = some suffix4024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.r T3_10.r.r T4_10.l.r T5_3.l.r ([186481568884775754] ++ tail) = some tail from by
      intro tail
      rfl) suffix4024
  | decide +kernel

theorem ok_root_10_10_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.r.v).add T4_10.l.v).add T5_3.l.v) T1_1.l T2_7.r T3_10.r T4_10.l T5_3.l suffix3730 = some suffix4024 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_7.r T3_10.r T4_10.l T5_3.l suffix3731 = some suffix4024
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3930)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3831)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3827)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3764)
            · exact ok_root_10_10_3_b12_b0
            · exact ok_root_10_10_3_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3810)
            · exact ok_root_10_10_3_b12_b2
            · exact ok_root_10_10_3_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3829)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3828)
            · exact ok_root_10_10_3_b12_b4
            · exact ok_root_10_10_3_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3830)
            · exact ok_root_10_10_3_b12_b6
            · exact ok_root_10_10_3_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3926)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3896)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3863)
            · exact ok_root_10_10_3_b12_b8
            · exact ok_root_10_10_3_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3897)
            · exact ok_root_10_10_3_b12_b10
            · exact ok_root_10_10_3_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3928)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3927)
            · exact ok_root_10_10_3_b12_b12
            · exact ok_root_10_10_3_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3929)
            · exact ok_root_10_10_3_b12_b14
            · exact ok_root_10_10_3_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3973)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3969)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3967)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3945)
            · exact ok_root_10_10_3_b12_b16
            · exact ok_root_10_10_3_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3968)
            · exact ok_root_10_10_3_b12_b18
            · exact ok_root_10_10_3_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3971)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3970)
            · exact ok_root_10_10_3_b12_b20
            · exact ok_root_10_10_3_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3972)
            · exact ok_root_10_10_3_b12_b22
            · exact ok_root_10_10_3_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4020)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4018)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3987)
            · exact ok_root_10_10_3_b12_b24
            · exact ok_root_10_10_3_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4019)
            · exact ok_root_10_10_3_b12_b26
            · exact ok_root_10_10_3_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4022)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4021)
            · exact ok_root_10_10_3_b12_b28
            · exact ok_root_10_10_3_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4023)
            · exact ok_root_10_10_3_b12_b30
            · exact ok_root_10_10_3_b12_b31

theorem ok_root_10_10_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.r.v).add T4_10.l.v).add T5_3.r.v) T1_1.l T2_7.r T3_10.r T4_10.l T5_3.r suffix4024 = some suffix4149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.r.v).add T4_10.l.v).add T5_3.r.v) T1_1.l T2_7.r T3_10.r T4_10.l T5_3.r ([0, 0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 710600629722182254, 88527685512517306, 160577041173845882, 485091086377686506, 7384053145802930, 0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 997876818046359386, 0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 763636646217259202, 565329235346987514, 826801664676599978, 304111566473665258, 592596823214922130, 439633127099970286, 9, 7208260772336858, 232476339863967282, 349921774147966034, 7252223411566466, 0, 319, 319, 319, 319, 319, 319, 319, 319, 781519669583788098, 319, 319, 319, 655550821303597314, 319, 319, 1015, 9, 319, 1015, 1015, 319, 1015, 799525272042354546, 1015, 1015, 1015, 1015, 538466027160590514, 925617266157229418, 465590397138581762, 9, 583194160421771458, 664584409378338658, 240902996677138890, 331300444859086962] ++ tail) = some tail from by
      intro tail
      rfl) suffix4149
  | decide +kernel

theorem ok_root_10_10_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_3.l.v) T1_1.l T2_7.r T3_10.r T4_10.r T5_3.l suffix4149 = some suffix4153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_3.l.v) T1_1.l T2_7.r T3_10.r T4_10.r T5_3.l ([0, 5444377170395078, 6073425911725670, 6486851175333158] ++ tail) = some tail from by
      intro tail
      rfl) suffix4153
  | decide +kernel

theorem ok_root_10_10_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_3.r.v) T1_1.l T2_7.r T3_10.r T4_10.r T5_3.r suffix4153 = some suffix4156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_3.r.v) T1_1.l T2_7.r T3_10.r T4_10.r T5_3.r ([0, 249557725648788622, 96919466570423258] ++ tail) = some tail from by
      intro tail
      rfl) suffix4156
  | decide +kernel

theorem ok_root_10_10_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_3.l.v) T1_1.r T2_7.l T3_10.l T4_10.l T5_3.l suffix4156 = some suffix4156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_3.l.v) T1_1.r T2_7.l T3_10.l T4_10.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4156
  | decide +kernel

theorem ok_root_10_10_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_3.r.v) T1_1.r T2_7.l T3_10.l T4_10.l T5_3.r suffix4156 = some suffix4156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_3.r.v) T1_1.r T2_7.l T3_10.l T4_10.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4156
  | decide +kernel

theorem ok_root_10_10_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_3.l.v) T1_1.r T2_7.l T3_10.l T4_10.r T5_3.l suffix4156 = some suffix4156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_3.l.v) T1_1.r T2_7.l T3_10.l T4_10.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4156
  | decide +kernel

theorem ok_root_10_10_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_3.r.v) T1_1.r T2_7.l T3_10.l T4_10.r T5_3.r suffix4156 = some suffix4156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_3.r.v) T1_1.r T2_7.l T3_10.l T4_10.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4156
  | decide +kernel

theorem ok_root_10_10_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_3.l.v) T1_1.r T2_7.l T3_10.r T4_10.l T5_3.l suffix4156 = some suffix4157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_3.l.v) T1_1.r T2_7.l T3_10.r T4_10.l T5_3.l ([6381453245662442] ++ tail) = some tail from by
      intro tail
      rfl) suffix4157
  | decide +kernel

theorem ok_root_10_10_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_3.r.v) T1_1.r T2_7.l T3_10.r T4_10.l T5_3.r suffix4157 = some suffix4157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_3.r.v) T1_1.r T2_7.l T3_10.r T4_10.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4157
  | decide +kernel

theorem ok_root_10_10_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_3.l.v) T1_1.r T2_7.l T3_10.r T4_10.r T5_3.l suffix4157 = some suffix4157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_3.l.v) T1_1.r T2_7.l T3_10.r T4_10.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4157
  | decide +kernel

theorem ok_root_10_10_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_3.r.v) T1_1.r T2_7.l T3_10.r T4_10.r T5_3.r suffix4157 = some suffix4157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_3.r.v) T1_1.r T2_7.l T3_10.r T4_10.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4157
  | decide +kernel

theorem ok_root_10_10_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_10.l.v).add T5_3.l.v) T1_1.r T2_7.r T3_10.l T4_10.l T5_3.l suffix4157 = some suffix4158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_10.l.v).add T5_3.l.v) T1_1.r T2_7.r T3_10.l T4_10.l T5_3.l ([1999606376818763338] ++ tail) = some tail from by
      intro tail
      rfl) suffix4158
  | decide +kernel

theorem ok_root_10_10_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_10.l.v).add T5_3.r.v) T1_1.r T2_7.r T3_10.l T4_10.l T5_3.r suffix4158 = some suffix4159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_10.l.v).add T5_3.r.v) T1_1.r T2_7.r T3_10.l T4_10.l T5_3.r ([2044959686190170390] ++ tail) = some tail from by
      intro tail
      rfl) suffix4159
  | decide +kernel

theorem ok_root_10_10_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_10.r.v).add T5_3.l.v) T1_1.r T2_7.r T3_10.l T4_10.r T5_3.l suffix4159 = some suffix4159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_10.r.v).add T5_3.l.v) T1_1.r T2_7.r T3_10.l T4_10.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4159
  | decide +kernel

theorem ok_root_10_10_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_10.r.v).add T5_3.r.v) T1_1.r T2_7.r T3_10.l T4_10.r T5_3.r suffix4159 = some suffix4159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_10.r.v).add T5_3.r.v) T1_1.r T2_7.r T3_10.l T4_10.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4159
  | decide +kernel

theorem ok_root_10_10_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_10.l.v).add T5_3.l.v) T1_1.r T2_7.r T3_10.r T4_10.l T5_3.l suffix4159 = some suffix4167 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_10.l.v).add T5_3.l.v) T1_1.r T2_7.r T3_10.r T4_10.l T5_3.l ([0, 564977452037948674, 204997344927586074, 17, 1041523383152683082, 609388924788460226, 600759957894101298, 249435206645045794] ++ tail) = some tail from by
      intro tail
      rfl) suffix4167
  | decide +kernel

theorem ok_root_10_10_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_10.l.v).add T5_3.r.v) T1_1.r T2_7.r T3_10.r T4_10.l T5_3.r suffix4167 = some suffix4175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_10.l.v).add T5_3.r.v) T1_1.r T2_7.r T3_10.r T4_10.l T5_3.r ([0, 628582001075585582, 313426783905764642, 1015055939621877266, 1042552526677529618, 646139002089043866, 718513255681111586, 312855037574011042] ++ tail) = some tail from by
      intro tail
      rfl) suffix4175
  | decide +kernel

theorem ok_root_10_10_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_3.l.v) T1_1.r T2_7.r T3_10.r T4_10.r T5_3.l suffix4175 = some suffix4175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_3.l.v) T1_1.r T2_7.r T3_10.r T4_10.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4175
  | decide +kernel

theorem ok_root_10_10_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_3.r.v) T1_1.r T2_7.r T3_10.r T4_10.r T5_3.r suffix4175 = some suffix4176 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_3.r.v) T1_1.r T2_7.r T3_10.r T4_10.r T5_3.r ([266829481540347938] ++ tail) = some tail from by
      intro tail
      rfl) suffix4176
  | decide +kernel

theorem ok_root_10_10_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_7.v).add T3_10.v).add T4_10.v).add T5_3.v) T1_1 T2_7 T3_10 T4_10 T5_3 suffix3404 = some suffix4176 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_7 T3_10 T4_10 T5_3 suffix3405 = some suffix4176
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4156)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3508)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3444)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3444)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3442)
            · exact ok_root_10_10_3_b0
            · exact ok_root_10_10_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3444)
            · exact ok_root_10_10_3_b2
            · exact ok_root_10_10_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3507)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3504)
            · exact ok_root_10_10_3_b4
            · exact ok_root_10_10_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3508)
            · exact ok_root_10_10_3_b6
            · exact ok_root_10_10_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3730)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3728)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3675)
            · exact ok_root_10_10_3_b8
            · exact ok_root_10_10_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3729)
            · exact ok_root_10_10_3_b10
            · exact ok_root_10_10_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4149)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4024)
            · exact ok_root_10_10_3_b12
            · exact ok_root_10_10_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4153)
            · exact ok_root_10_10_3_b14
            · exact ok_root_10_10_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4156)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4156)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4156)
            · exact ok_root_10_10_3_b16
            · exact ok_root_10_10_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4156)
            · exact ok_root_10_10_3_b18
            · exact ok_root_10_10_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
            · exact ok_root_10_10_3_b20
            · exact ok_root_10_10_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
            · exact ok_root_10_10_3_b22
            · exact ok_root_10_10_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4159)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4159)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4158)
            · exact ok_root_10_10_3_b24
            · exact ok_root_10_10_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4159)
            · exact ok_root_10_10_3_b26
            · exact ok_root_10_10_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4175)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4167)
            · exact ok_root_10_10_3_b28
            · exact ok_root_10_10_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4175)
            · exact ok_root_10_10_3_b30
            · exact ok_root_10_10_3_b31

theorem ok_root_10_10_4 : run_root_10_10 T5_4 suffix4176 = some suffix4180 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_10 T5_4 ([0, 0, 0, 1434084219659457182] ++ tail) = some tail from by
      intro tail
      rfl) suffix4180
  | decide +kernel

theorem ok_root_10_10_5 : run_root_10_10 T5_5 suffix4180 = some suffix4180 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_10 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4180
  | decide +kernel

theorem ok_root_10_10_6 : run_root_10_10 T5_6 suffix4180 = some suffix4180 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_10 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4180
  | decide +kernel

theorem ok_root_10_10_7 : run_root_10_10 T5_7 suffix4180 = some suffix4180 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_10 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4180
  | decide +kernel

theorem ok_root_10_10_8 : run_root_10_10 T5_8 suffix4180 = some suffix4180 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_10 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4180
  | decide +kernel

theorem ok_root_10_10_9 : run_root_10_10 T5_9 suffix4180 = some suffix4180 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_10 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4180
  | decide +kernel

theorem ok_root_10_10_10 : run_root_10_10 T5_10 suffix4180 = some suffix4180 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_10 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4180
  | decide +kernel

theorem ok_root_10_10_11 : run_root_10_10 T5_11 suffix4180 = some suffix4180 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_10 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4180
  | decide +kernel

theorem ok_root_10_10 : run_root_10 T4_10 suffix3330 = some suffix4180 := by
  have h12 : allH [] run_root_10_10 suffix4180 = some suffix4180 := rfl
  have h11 := prepend (f := run_root_10_10) ok_root_10_10_11 h12
  have h10 := prepend (f := run_root_10_10) ok_root_10_10_10 h11
  have h9 := prepend (f := run_root_10_10) ok_root_10_10_9 h10
  have h8 := prepend (f := run_root_10_10) ok_root_10_10_8 h9
  have h7 := prepend (f := run_root_10_10) ok_root_10_10_7 h8
  have h6 := prepend (f := run_root_10_10) ok_root_10_10_6 h7
  have h5 := prepend (f := run_root_10_10) ok_root_10_10_5 h6
  have h4 := prepend (f := run_root_10_10) ok_root_10_10_4 h5
  have h3 := prepend (f := run_root_10_10) ok_root_10_10_3 h4
  have h2 := prepend (f := run_root_10_10) ok_root_10_10_2 h3
  have h1 := prepend (f := run_root_10_10) ok_root_10_10_1 h2
  have h0 := prepend (f := run_root_10_10) ok_root_10_10_0 h1
  exact h0

theorem ok_root_10_11 : run_root_10 T4_11 suffix4180 = some suffix4181 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_11 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4181
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix693 = some suffix4181 := by
  have h12 : allH [] run_root_10 suffix4181 = some suffix4181 := rfl
  have h11 := prepend (f := run_root_10) ok_root_10_11 h12
  have h10 := prepend (f := run_root_10) ok_root_10_10 h11
  have h9 := prepend (f := run_root_10) ok_root_10_9 h10
  have h8 := prepend (f := run_root_10) ok_root_10_8 h9
  have h7 := prepend (f := run_root_10) ok_root_10_7 h8
  have h6 := prepend (f := run_root_10) ok_root_10_6 h7
  have h5 := prepend (f := run_root_10) ok_root_10_5 h6
  have h4 := prepend (f := run_root_10) ok_root_10_4 h5
  have h3 := prepend (f := run_root_10) ok_root_10_3 h4
  have h2 := prepend (f := run_root_10) ok_root_10_2 h3
  have h1 := prepend (f := run_root_10) ok_root_10_1 h2
  have h0 := prepend (f := run_root_10) ok_root_10_0 h1
  exact h0

theorem ok_root_11 : run_root T3_11 suffix4181 = some suffix4230 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([3332671547674207346, 3414466923544076294, 2981390990833387330, 13, 3271763395638591494, 34208013999492454, 2929287031545481074, 0, 0, 3137866280984385474, 2227848060436154786, 7266010845662202, 6827747140061898, 0, 862777975825368650, 6864919556753690, 1686268203851368642, 537621601476381466, 654407328717342962, 0, 1151237051493896958, 7111614680331890, 628907456684430150, 1677498500415903394, 1920982988955325690, 736061460945754434, 1245284629485721458, 114925352665908314, 1758211450089145410, 861801610749347546, 1190872247293408418, 0, 2182583477949458906, 6880300997102162, 0, 6249081501658126, 0, 6943741345736978, 7216858869110490, 6425261608827746, 493086700516415946, 6495028948941862, 6653693990755298, 6073606925879602, 384657545409271618, 0, 1254432153928734802, 5293108005105510, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4230
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_1.v).add T2_7.v) T1_1 T2_7 L3 L4 L5 suffix0 = some suffix4230 := by
  have h12 : allH [] run_root suffix4230 = some suffix4230 := rfl
  have h11 := prepend (f := run_root) ok_root_11 h12
  have h10 := prepend (f := run_root) ok_root_10 h11
  have h9 := prepend (f := run_root) ok_root_9 h10
  have h8 := prepend (f := run_root) ok_root_8 h9
  have h7 := prepend (f := run_root) ok_root_7 h8
  have h6 := prepend (f := run_root) ok_root_6 h7
  have h5 := prepend (f := run_root) ok_root_5 h6
  have h4 := prepend (f := run_root) ok_root_4 h5
  have h3 := prepend (f := run_root) ok_root_3 h4
  have h2 := prepend (f := run_root) ok_root_2 h3
  have h1 := prepend (f := run_root) ok_root_1 h2
  have h0 := prepend (f := run_root) ok_root_0 h1
  exact h0

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_07
