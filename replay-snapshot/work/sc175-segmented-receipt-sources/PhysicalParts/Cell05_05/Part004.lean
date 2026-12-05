import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell05_05.Part003

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_2_3_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_5.l.r T3_7.r.r T4_2.r.r T5_3.l.l suffix4288 = some suffix4289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_5.l.r T3_7.r.r T4_2.r.r T5_3.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4289
  | decide +kernel

theorem ok_root_7_2_3_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_5.l.r T3_7.r.r T4_2.r.r T5_3.l.r suffix4289 = some suffix4290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_5.l.r T3_7.r.r T4_2.r.r T5_3.l.r ([3236786317796959506] ++ tail) = some tail from by
      intro tail
      rfl) suffix4290
  | decide +kernel

theorem ok_root_7_2_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_7.r.v).add T4_2.r.v).add T5_3.l.v) T1_5.l T2_5.l T3_7.r T4_2.r T5_3.l suffix3993 = some suffix4290 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_5.l T3_7.r T4_2.r T5_3.l suffix3994 = some suffix4290
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4079)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4072)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4054)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4052)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4023)
            · exact ok_root_7_2_3_b6_b0
            · exact ok_root_7_2_3_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4053)
            · exact ok_root_7_2_3_b6_b2
            · exact ok_root_7_2_3_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4070)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4055)
            · exact ok_root_7_2_3_b6_b4
            · exact ok_root_7_2_3_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4071)
            · exact ok_root_7_2_3_b6_b6
            · exact ok_root_7_2_3_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4076)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4074)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4073)
            · exact ok_root_7_2_3_b6_b8
            · exact ok_root_7_2_3_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4075)
            · exact ok_root_7_2_3_b6_b10
            · exact ok_root_7_2_3_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4078)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4077)
            · exact ok_root_7_2_3_b6_b12
            · exact ok_root_7_2_3_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4078)
            · exact ok_root_7_2_3_b6_b14
            · exact ok_root_7_2_3_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4268)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4200)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4145)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4112)
            · exact ok_root_7_2_3_b6_b16
            · exact ok_root_7_2_3_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4167)
            · exact ok_root_7_2_3_b6_b18
            · exact ok_root_7_2_3_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4234)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4201)
            · exact ok_root_7_2_3_b6_b20
            · exact ok_root_7_2_3_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4235)
            · exact ok_root_7_2_3_b6_b22
            · exact ok_root_7_2_3_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4272)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4270)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4269)
            · exact ok_root_7_2_3_b6_b24
            · exact ok_root_7_2_3_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4271)
            · exact ok_root_7_2_3_b6_b26
            · exact ok_root_7_2_3_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4288)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4273)
            · exact ok_root_7_2_3_b6_b28
            · exact ok_root_7_2_3_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4289)
            · exact ok_root_7_2_3_b6_b30
            · exact ok_root_7_2_3_b6_b31

theorem ok_root_7_2_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_7.r.v).add T4_2.r.v).add T5_3.r.v) T1_5.l T2_5.l T3_7.r T4_2.r T5_3.r suffix4290 = some suffix4435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_7.r.v).add T4_2.r.v).add T5_3.r.v) T1_5.l T2_5.l T3_7.r T4_2.r T5_3.r ([0, 0, 2324527701791144666, 1031, 1031, 1031, 2644098359812753946, 2819909946971274054, 9, 2048210658679895834, 2281408561558855094, 0, 2039616772717795018, 3432046389223600126, 3172434101262175742, 2786584685308069682, 0, 395, 395, 1031, 1262779877082275254, 395, 395, 395, 1031, 395, 3310644041104419638, 395, 395, 1031, 2419538657620736398, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 1667457390586371926, 395, 395, 395, 395, 1695494212209875634, 0, 1031, 1031, 1031, 1031, 1031, 1031, 2550262169833652222, 2640667993084542974, 1031, 1453161368617228658, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 4121665575644568614, 1748895639950859990, 2730740234664312830, 1031, 1031, 1031, 1031, 1912053498313186034, 0, 395, 395, 1031, 395, 1031, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 1381600780242392434, 0, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 395, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1696817139970742066, 0, 3386809590973036814, 3639177930800626250, 2901018926888085442, 3085846530869229746, 395, 4427044021433137646, 395, 395, 395, 3067779858312399002, 3918656087021406074, 2270912464495320102, 3699504791543053550, 2406965217067015198, 0, 9, 395, 395, 395, 395, 3147352042333847598, 9, 3048281647319299130, 2174198030809437874] ++ tail) = some tail from by
      intro tail
      rfl) suffix4435
  | decide +kernel

theorem ok_root_7_2_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_7.l.v).add T4_2.l.v).add T5_3.l.v) T1_5.l T2_5.r T3_7.l T4_2.l T5_3.l suffix4435 = some suffix4436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_7.l.v).add T4_2.l.v).add T5_3.l.v) T1_5.l T2_5.r T3_7.l T4_2.l T5_3.l ([3161533073836616442] ++ tail) = some tail from by
      intro tail
      rfl) suffix4436
  | decide +kernel

theorem ok_root_7_2_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_7.l.v).add T4_2.l.v).add T5_3.r.v) T1_5.l T2_5.r T3_7.l T4_2.l T5_3.r suffix4436 = some suffix4436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_7.l.v).add T4_2.l.v).add T5_3.r.v) T1_5.l T2_5.r T3_7.l T4_2.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4436
  | decide +kernel

theorem ok_root_7_2_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_7.l.v).add T4_2.r.v).add T5_3.l.v) T1_5.l T2_5.r T3_7.l T4_2.r T5_3.l suffix4436 = some suffix4437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_7.l.v).add T4_2.r.v).add T5_3.l.v) T1_5.l T2_5.r T3_7.l T4_2.r T5_3.l ([3976700467847499222] ++ tail) = some tail from by
      intro tail
      rfl) suffix4437
  | decide +kernel

theorem ok_root_7_2_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_7.l.v).add T4_2.r.v).add T5_3.r.v) T1_5.l T2_5.r T3_7.l T4_2.r T5_3.r suffix4437 = some suffix4438 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_7.l.v).add T4_2.r.v).add T5_3.r.v) T1_5.l T2_5.r T3_7.l T4_2.r T5_3.r ([3449763321624767670] ++ tail) = some tail from by
      intro tail
      rfl) suffix4438
  | decide +kernel

theorem ok_root_7_2_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_7.r.v).add T4_2.l.v).add T5_3.l.v) T1_5.l T2_5.r T3_7.r T4_2.l T5_3.l suffix4438 = some suffix4439 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_7.r.v).add T4_2.l.v).add T5_3.l.v) T1_5.l T2_5.r T3_7.r T4_2.l T5_3.l ([4418035752134718658] ++ tail) = some tail from by
      intro tail
      rfl) suffix4439
  | decide +kernel

theorem ok_root_7_2_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_7.r.v).add T4_2.l.v).add T5_3.r.v) T1_5.l T2_5.r T3_7.r T4_2.l T5_3.r suffix4439 = some suffix4440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_7.r.v).add T4_2.l.v).add T5_3.r.v) T1_5.l T2_5.r T3_7.r T4_2.l T5_3.r ([3350684637405242954] ++ tail) = some tail from by
      intro tail
      rfl) suffix4440
  | decide +kernel

theorem ok_root_7_2_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_7.r.v).add T4_2.r.v).add T5_3.l.v) T1_5.l T2_5.r T3_7.r T4_2.r T5_3.l suffix4440 = some suffix4441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_7.r.v).add T4_2.r.v).add T5_3.l.v) T1_5.l T2_5.r T3_7.r T4_2.r T5_3.l ([4459320103169238394] ++ tail) = some tail from by
      intro tail
      rfl) suffix4441
  | decide +kernel

theorem ok_root_7_2_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_7.r.v).add T4_2.r.v).add T5_3.r.v) T1_5.l T2_5.r T3_7.r T4_2.r T5_3.r suffix4441 = some suffix4446 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_7.r.v).add T4_2.r.v).add T5_3.r.v) T1_5.l T2_5.r T3_7.r T4_2.r T5_3.r ([0, 4183848931411110746, 3789005037286337506, 3556207640556339654, 3308641601875486154] ++ tail) = some tail from by
      intro tail
      rfl) suffix4446
  | decide +kernel

theorem ok_root_7_2_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_7.l.v).add T4_2.l.v).add T5_3.l.v) T1_5.r T2_5.l T3_7.l T4_2.l T5_3.l suffix4446 = some suffix4501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_7.l.v).add T4_2.l.v).add T5_3.l.v) T1_5.r T2_5.l T3_7.l T4_2.l T5_3.l ([0, 3107491139765464470, 0, 395, 395, 395, 395, 395, 395, 4129808282499888530, 0, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 0, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 3616397176511187698, 4237894551680071274, 3481290652206409682, 4607452890740701202, 0, 395, 395, 395, 395] ++ tail) = some tail from by
      intro tail
      rfl) suffix4501
  | decide +kernel

theorem ok_root_7_2_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_7.l.v).add T4_2.l.v).add T5_3.r.v) T1_5.r T2_5.l T3_7.l T4_2.l T5_3.r suffix4501 = some suffix4508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_7.l.v).add T4_2.l.v).add T5_3.r.v) T1_5.r T2_5.l T3_7.l T4_2.l T5_3.r ([0, 17, 2810254445560269982, 17, 2936355681761724690, 3116543715964979930, 3296642870225578514] ++ tail) = some tail from by
      intro tail
      rfl) suffix4508
  | decide +kernel

theorem ok_root_7_2_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_7.l.v).add T4_2.r.v).add T5_3.l.v) T1_5.r T2_5.l T3_7.l T4_2.r T5_3.l suffix4508 = some suffix4540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_7.l.v).add T4_2.r.v).add T5_3.l.v) T1_5.r T2_5.l T3_7.l T4_2.r T5_3.l ([0, 0, 21, 867, 395, 4607547718913211878, 21, 0, 3251605820498546686, 395, 3287827942610554878, 2765569420236255230, 395, 395, 4608630993061804514, 395, 395, 395, 4382007578791984950, 3431855041175416830, 395, 395, 4608851152837986530, 395, 395, 3589375620861456374, 4509536995460656390, 4247894094876119038, 4192857095397903646, 4607776495549894406, 4607313003746323478, 4608345557068176798] ++ tail) = some tail from by
      intro tail
      rfl) suffix4540
  | decide +kernel

theorem ok_root_7_2_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_7.l.v).add T4_2.r.v).add T5_3.r.v) T1_5.r T2_5.l T3_7.l T4_2.r T5_3.r suffix4540 = some suffix4549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_7.l.v).add T4_2.r.v).add T5_3.r.v) T1_5.r T2_5.l T3_7.l T4_2.r T5_3.r ([0, 3098493652163559422, 2261747823487753670, 2991686100814143230, 3386714128375164326, 3733930425812082686, 3405064354603736374, 5, 3688455848718593046] ++ tail) = some tail from by
      intro tail
      rfl) suffix4549
  | decide +kernel

theorem ok_root_7_2_3_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.l T3_7.r.l T4_2.l.l T5_3.l.l suffix4550 = some suffix4570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.l T3_7.r.l T4_2.l.l T5_3.l.l ([0, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395] ++ tail) = some tail from by
      intro tail
      rfl) suffix4570
  | decide +kernel

theorem ok_root_7_2_3_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.l T3_7.r.l T4_2.l.l T5_3.l.r suffix4570 = some suffix4595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.l T3_7.r.l T4_2.l.l T5_3.l.r ([0, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395] ++ tail) = some tail from by
      intro tail
      rfl) suffix4595
  | decide +kernel

theorem ok_root_7_2_3_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.l T3_7.r.l T4_2.l.r T5_3.l.l suffix4595 = some suffix4626 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.l T3_7.r.l T4_2.l.r T5_3.l.l ([0, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 4050627231041091106, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 867, 395] ++ tail) = some tail from by
      intro tail
      rfl) suffix4626
  | decide +kernel

theorem ok_root_7_2_3_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.l T3_7.r.l T4_2.l.r T5_3.l.r suffix4626 = some suffix4659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.l T3_7.r.l T4_2.l.r T5_3.l.r ([0, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395] ++ tail) = some tail from by
      intro tail
      rfl) suffix4659
  | decide +kernel

theorem ok_root_7_2_3_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.l T3_7.r.r T4_2.l.l T5_3.l.l suffix4659 = some suffix4660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.l T3_7.r.r T4_2.l.l T5_3.l.l ([2921368880140410886] ++ tail) = some tail from by
      intro tail
      rfl) suffix4660
  | decide +kernel

theorem ok_root_7_2_3_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.l T3_7.r.r T4_2.l.l T5_3.l.r suffix4660 = some suffix4684 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.l T3_7.r.r T4_2.l.l T5_3.l.r ([0, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395] ++ tail) = some tail from by
      intro tail
      rfl) suffix4684
  | decide +kernel

theorem ok_root_7_2_3_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.l T3_7.r.r T4_2.l.r T5_3.l.l suffix4684 = some suffix4715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.l T3_7.r.r T4_2.l.r T5_3.l.l ([0, 395, 395, 395, 395, 395, 395, 867, 395, 395, 395, 3529661030931189806, 395, 395, 3138011089467023366, 395, 395, 395, 395, 395, 867, 395, 867, 395, 1, 395, 867, 395, 395, 1, 395] ++ tail) = some tail from by
      intro tail
      rfl) suffix4715
  | decide +kernel

theorem ok_root_7_2_3_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.l T3_7.r.r T4_2.l.r T5_3.l.r suffix4715 = some suffix4748 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.l T3_7.r.r T4_2.l.r T5_3.l.r ([0, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395] ++ tail) = some tail from by
      intro tail
      rfl) suffix4748
  | decide +kernel

theorem ok_root_7_2_3_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.r T3_7.r.l T4_2.l.l T5_3.l.l suffix4748 = some suffix4748 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.r T3_7.r.l T4_2.l.l T5_3.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4748
  | decide +kernel

theorem ok_root_7_2_3_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.r T3_7.r.l T4_2.l.l T5_3.l.r suffix4748 = some suffix4749 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.r T3_7.r.l T4_2.l.l T5_3.l.r ([4040412927779753990] ++ tail) = some tail from by
      intro tail
      rfl) suffix4749
  | decide +kernel

theorem ok_root_7_2_3_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.r T3_7.r.l T4_2.l.r T5_3.l.l suffix4749 = some suffix4750 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.r T3_7.r.l T4_2.l.r T5_3.l.l ([4590927245509071470] ++ tail) = some tail from by
      intro tail
      rfl) suffix4750
  | decide +kernel

theorem ok_root_7_2_3_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.r T3_7.r.l T4_2.l.r T5_3.l.r suffix4750 = some suffix4766 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.r T3_7.r.l T4_2.l.r T5_3.l.r ([0, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395] ++ tail) = some tail from by
      intro tail
      rfl) suffix4766
  | decide +kernel

theorem ok_root_7_2_3_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.r T3_7.r.r T4_2.l.l T5_3.l.l suffix4766 = some suffix4766 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.r T3_7.r.r T4_2.l.l T5_3.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4766
  | decide +kernel

theorem ok_root_7_2_3_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.r T3_7.r.r T4_2.l.l T5_3.l.r suffix4766 = some suffix4767 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.r T3_7.r.r T4_2.l.l T5_3.l.r ([2885067696295550982] ++ tail) = some tail from by
      intro tail
      rfl) suffix4767
  | decide +kernel

theorem ok_root_7_2_3_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.r T3_7.r.r T4_2.l.r T5_3.l.l suffix4767 = some suffix4768 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.r T3_7.r.r T4_2.l.r T5_3.l.l ([3461843849547882502] ++ tail) = some tail from by
      intro tail
      rfl) suffix4768
  | decide +kernel

theorem ok_root_7_2_3_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.r T3_7.r.r T4_2.l.r T5_3.l.r suffix4768 = some suffix4769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.r T3_7.r.r T4_2.l.r T5_3.l.r ([4143950580809453582] ++ tail) = some tail from by
      intro tail
      rfl) suffix4769
  | decide +kernel

theorem ok_root_7_2_3_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.r T2_5.l.l T3_7.r.l T4_2.l.l T5_3.l.l suffix4769 = some suffix4770 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.r T2_5.l.l T3_7.r.l T4_2.l.l T5_3.l.l ([3573529306613891078] ++ tail) = some tail from by
      intro tail
      rfl) suffix4770
  | decide +kernel

theorem ok_root_7_2_3_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.r T2_5.l.l T3_7.r.l T4_2.l.l T5_3.l.r suffix4770 = some suffix4771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.r T2_5.l.l T3_7.r.l T4_2.l.l T5_3.l.r ([4607625511741501530] ++ tail) = some tail from by
      intro tail
      rfl) suffix4771
  | decide +kernel

theorem ok_root_7_2_3_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.r T2_5.l.l T3_7.r.l T4_2.l.r T5_3.l.l suffix4771 = some suffix4782 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.r T2_5.l.l T3_7.r.l T4_2.l.r T5_3.l.l ([0, 395, 395, 395, 395, 867, 395, 395, 395, 395, 395] ++ tail) = some tail from by
      intro tail
      rfl) suffix4782
  | decide +kernel

theorem ok_root_7_2_3_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.r T2_5.l.l T3_7.r.l T4_2.l.r T5_3.l.r suffix4782 = some suffix4812 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.r T2_5.l.l T3_7.r.l T4_2.l.r T5_3.l.r ([0, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395] ++ tail) = some tail from by
      intro tail
      rfl) suffix4812
  | decide +kernel

theorem ok_root_7_2_3_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.r T2_5.l.l T3_7.r.r T4_2.l.l T5_3.l.l suffix4812 = some suffix4813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.r T2_5.l.l T3_7.r.r T4_2.l.l T5_3.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4813
  | decide +kernel

theorem ok_root_7_2_3_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.r T2_5.l.l T3_7.r.r T4_2.l.l T5_3.l.r suffix4813 = some suffix4814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.r T2_5.l.l T3_7.r.r T4_2.l.l T5_3.l.r ([2687103247652519942] ++ tail) = some tail from by
      intro tail
      rfl) suffix4814
  | decide +kernel

theorem ok_root_7_2_3_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.r T2_5.l.l T3_7.r.r T4_2.l.r T5_3.l.l suffix4814 = some suffix4815 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.r T2_5.l.l T3_7.r.r T4_2.l.r T5_3.l.l ([3083621526145302534] ++ tail) = some tail from by
      intro tail
      rfl) suffix4815
  | decide +kernel

theorem ok_root_7_2_3_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.r T2_5.l.l T3_7.r.r T4_2.l.r T5_3.l.r suffix4815 = some suffix4847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.r T2_5.l.l T3_7.r.r T4_2.l.r T5_3.l.r ([0, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395] ++ tail) = some tail from by
      intro tail
      rfl) suffix4847
  | decide +kernel

theorem ok_root_7_2_3_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.r T2_5.l.r T3_7.r.l T4_2.l.l T5_3.l.l suffix4847 = some suffix4847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.r T2_5.l.r T3_7.r.l T4_2.l.l T5_3.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4847
  | decide +kernel

theorem ok_root_7_2_3_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.r T2_5.l.r T3_7.r.l T4_2.l.l T5_3.l.r suffix4847 = some suffix4848 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.r T2_5.l.r T3_7.r.l T4_2.l.l T5_3.l.r ([3626869364498358278] ++ tail) = some tail from by
      intro tail
      rfl) suffix4848
  | decide +kernel

theorem ok_root_7_2_3_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.r T2_5.l.r T3_7.r.l T4_2.l.r T5_3.l.l suffix4848 = some suffix4848 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.r T2_5.l.r T3_7.r.l T4_2.l.r T5_3.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4848
  | decide +kernel

theorem ok_root_7_2_3_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.r T2_5.l.r T3_7.r.l T4_2.l.r T5_3.l.r suffix4848 = some suffix4849 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.r T2_5.l.r T3_7.r.l T4_2.l.r T5_3.l.r ([4221475735210770438] ++ tail) = some tail from by
      intro tail
      rfl) suffix4849
  | decide +kernel

theorem ok_root_7_2_3_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.r T2_5.l.r T3_7.r.r T4_2.l.l T5_3.l.l suffix4849 = some suffix4849 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.r T2_5.l.r T3_7.r.r T4_2.l.l T5_3.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4849
  | decide +kernel

theorem ok_root_7_2_3_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.r T2_5.l.r T3_7.r.r T4_2.l.l T5_3.l.r suffix4849 = some suffix4850 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.r T2_5.l.r T3_7.r.r T4_2.l.l T5_3.l.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4850
  | decide +kernel

theorem ok_root_7_2_3_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.r T2_5.l.r T3_7.r.r T4_2.l.r T5_3.l.l suffix4850 = some suffix4851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.r T2_5.l.r T3_7.r.r T4_2.l.r T5_3.l.l ([3317667642762371078] ++ tail) = some tail from by
      intro tail
      rfl) suffix4851
  | decide +kernel

theorem ok_root_7_2_3_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.r T2_5.l.r T3_7.r.r T4_2.l.r T5_3.l.r suffix4851 = some suffix4852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.r T2_5.l.r T3_7.r.r T4_2.l.r T5_3.l.r ([3074403435398012934] ++ tail) = some tail from by
      intro tail
      rfl) suffix4852
  | decide +kernel

theorem ok_root_7_2_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_7.r.v).add T4_2.l.v).add T5_3.l.v) T1_5.r T2_5.l T3_7.r T4_2.l T5_3.l suffix4549 = some suffix4852 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.r T2_5.l T3_7.r T4_2.l T5_3.l suffix4550 = some suffix4852
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4769)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4748)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4659)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4595)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4570)
            · exact ok_root_7_2_3_b20_b0
            · exact ok_root_7_2_3_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4626)
            · exact ok_root_7_2_3_b20_b2
            · exact ok_root_7_2_3_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4684)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4660)
            · exact ok_root_7_2_3_b20_b4
            · exact ok_root_7_2_3_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4715)
            · exact ok_root_7_2_3_b20_b6
            · exact ok_root_7_2_3_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4766)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4749)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4748)
            · exact ok_root_7_2_3_b20_b8
            · exact ok_root_7_2_3_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4750)
            · exact ok_root_7_2_3_b20_b10
            · exact ok_root_7_2_3_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4767)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4766)
            · exact ok_root_7_2_3_b20_b12
            · exact ok_root_7_2_3_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4768)
            · exact ok_root_7_2_3_b20_b14
            · exact ok_root_7_2_3_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4847)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4812)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4771)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4770)
            · exact ok_root_7_2_3_b20_b16
            · exact ok_root_7_2_3_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4782)
            · exact ok_root_7_2_3_b20_b18
            · exact ok_root_7_2_3_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4814)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4813)
            · exact ok_root_7_2_3_b20_b20
            · exact ok_root_7_2_3_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4815)
            · exact ok_root_7_2_3_b20_b22
            · exact ok_root_7_2_3_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4849)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4848)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4847)
            · exact ok_root_7_2_3_b20_b24
            · exact ok_root_7_2_3_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4848)
            · exact ok_root_7_2_3_b20_b26
            · exact ok_root_7_2_3_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4850)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4849)
            · exact ok_root_7_2_3_b20_b28
            · exact ok_root_7_2_3_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4851)
            · exact ok_root_7_2_3_b20_b30
            · exact ok_root_7_2_3_b20_b31

theorem ok_root_7_2_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_7.r.v).add T4_2.l.v).add T5_3.r.v) T1_5.r T2_5.l T3_7.r T4_2.l T5_3.r suffix4852 = some suffix5019 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_7.r.v).add T4_2.l.v).add T5_3.r.v) T1_5.r T2_5.l T3_7.r T4_2.l T5_3.r ([0, 2756210981756154798, 1784749263164446282, 0, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 1749054717901707226, 0, 395, 395, 395, 395, 395, 395, 395, 395, 395, 0, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 1408605606427914446, 3305650517482799526, 3810052143425594630, 2459457976655271786, 2542680411249639430, 0, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 2092558622433087494, 2793722705413021806, 2154273130926756986, 0, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 2163596989697258962, 2380832600288305158, 1939489333305253894, 0, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 1912881195239469062, 3351530929953832966, 3932495110328606726, 2748216118178698474, 2650775709905059846, 4094407905352769542, 2407749023253471238] ++ tail) = some tail from by
      intro tail
      rfl) suffix5019
  | decide +kernel

theorem ok_root_7_2_3_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.l T3_7.r.l T4_2.r.l T5_3.l.l suffix5020 = some suffix5047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.l T3_7.r.l T4_2.r.l T5_3.l.l ([0, 867, 395, 867, 867, 395, 395, 867, 395, 21, 395, 3969597622103480146, 867, 395, 3646059729223078994, 3637175675379626966, 867, 395, 867, 867, 395, 867, 395, 395, 867, 395, 867] ++ tail) = some tail from by
      intro tail
      rfl) suffix5047
  | decide +kernel

theorem ok_root_7_2_3_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.l T3_7.r.l T4_2.r.l T5_3.l.r suffix5047 = some suffix5080 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.l T3_7.r.l T4_2.r.l T5_3.l.r ([0, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395] ++ tail) = some tail from by
      intro tail
      rfl) suffix5080
  | decide +kernel

theorem ok_root_7_2_3_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.l T3_7.r.l T4_2.r.r T5_3.l.l suffix5080 = some suffix5096 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.l T3_7.r.l T4_2.r.r T5_3.l.l ([0, 867, 1031, 3852715138082699338, 867, 867, 1031, 21, 13, 3592104494683419802, 13, 867, 867, 867, 867, 867] ++ tail) = some tail from by
      intro tail
      rfl) suffix5096
  | decide +kernel

theorem ok_root_7_2_3_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.l T3_7.r.l T4_2.r.r T5_3.l.r suffix5096 = some suffix5128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.l T3_7.r.l T4_2.r.r T5_3.l.r ([0, 1031, 1031, 1031, 1031, 1031, 395, 1031, 1031, 4005556050344401090, 4608692124039842270, 3870597595154852106, 4140496913363618950, 1031, 395, 1031, 1031, 867, 1031, 4230999914486212970, 1031, 867, 395, 1031, 1031, 4185717627558221850, 4608929966037063894, 4518790485818674182, 3673424374908420950, 395, 3619319606636455010, 1031] ++ tail) = some tail from by
      intro tail
      rfl) suffix5128
  | decide +kernel

theorem ok_root_7_2_3_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.l T3_7.r.r T4_2.r.l T5_3.l.l suffix5128 = some suffix5129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.l T3_7.r.r T4_2.r.l T5_3.l.l ([3444317351080910854] ++ tail) = some tail from by
      intro tail
      rfl) suffix5129
  | decide +kernel

theorem ok_root_7_2_3_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.l T3_7.r.r T4_2.r.l T5_3.l.r suffix5129 = some suffix5162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.l T3_7.r.r T4_2.r.l T5_3.l.r ([0, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395] ++ tail) = some tail from by
      intro tail
      rfl) suffix5162
  | decide +kernel

theorem ok_root_7_2_3_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.l T3_7.r.r T4_2.r.r T5_3.l.l suffix5162 = some suffix5163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.l T3_7.r.r T4_2.r.r T5_3.l.l ([3502872529937244702] ++ tail) = some tail from by
      intro tail
      rfl) suffix5163
  | decide +kernel

theorem ok_root_7_2_3_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.l T3_7.r.r T4_2.r.r T5_3.l.r suffix5163 = some suffix5196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.l T3_7.r.r T4_2.r.r T5_3.l.r ([0, 1031, 395, 1031, 1031, 1031, 395, 1031, 1031, 1031, 395, 1031, 1031, 1031, 395, 1031, 1031, 395, 395, 867, 1031, 867, 395, 1031, 1031, 867, 395, 1031, 1031, 1031, 395, 1031, 1031] ++ tail) = some tail from by
      intro tail
      rfl) suffix5196
  | decide +kernel

theorem ok_root_7_2_3_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.r T3_7.r.l T4_2.r.l T5_3.l.l suffix5196 = some suffix5197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.r T3_7.r.l T4_2.r.l T5_3.l.l ([4005916690745423258] ++ tail) = some tail from by
      intro tail
      rfl) suffix5197
  | decide +kernel

theorem ok_root_7_2_3_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.r T3_7.r.l T4_2.r.l T5_3.l.r suffix5197 = some suffix5217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.r T3_7.r.l T4_2.r.l T5_3.l.r ([0, 395, 395, 4059396935641438258, 4608116134780262426, 395, 395, 3646112505848280082, 395, 395, 3700014963846452346, 395, 395, 395, 395, 395, 395, 395, 395, 3817161330716283798] ++ tail) = some tail from by
      intro tail
      rfl) suffix5217
  | decide +kernel

theorem ok_root_7_2_3_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.r T3_7.r.l T4_2.r.r T5_3.l.l suffix5217 = some suffix5218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.r T3_7.r.l T4_2.r.r T5_3.l.l ([3699900614494062410] ++ tail) = some tail from by
      intro tail
      rfl) suffix5218
  | decide +kernel

theorem ok_root_7_2_3_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.r T3_7.r.l T4_2.r.r T5_3.l.r suffix5218 = some suffix5231 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.r T3_7.r.l T4_2.r.r T5_3.l.r ([0, 21, 4203230648639486658, 3583062111023043810, 4608682907577321418, 3528992527165121946, 3511136458531046810, 3600979752467314010, 21, 3673160491849561162, 4608925211940640546, 3637281228570944738, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5231
  | decide +kernel

theorem ok_root_7_2_3_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.r T3_7.r.r T4_2.r.l T5_3.l.l suffix5231 = some suffix5232 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.r T3_7.r.r T4_2.r.l T5_3.l.l ([3673679462067314990] ++ tail) = some tail from by
      intro tail
      rfl) suffix5232
  | decide +kernel

theorem ok_root_7_2_3_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.r T3_7.r.r T4_2.r.l T5_3.l.r suffix5232 = some suffix5233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.r T3_7.r.r T4_2.r.l T5_3.l.r ([4608572750974354018] ++ tail) = some tail from by
      intro tail
      rfl) suffix5233
  | decide +kernel

theorem ok_root_7_2_3_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.r T3_7.r.r T4_2.r.r T5_3.l.l suffix5233 = some suffix5234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.r T3_7.r.r T4_2.r.r T5_3.l.l ([3484387540011066366] ++ tail) = some tail from by
      intro tail
      rfl) suffix5234
  | decide +kernel

theorem ok_root_7_2_3_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.r T3_7.r.r T4_2.r.r T5_3.l.r suffix5234 = some suffix5235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.r T3_7.r.r T4_2.r.r T5_3.l.r ([3529806166821462670] ++ tail) = some tail from by
      intro tail
      rfl) suffix5235
  | decide +kernel

theorem ok_root_7_2_3_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.r.r T2_5.l.l T3_7.r.l T4_2.r.l T5_3.l.l suffix5235 = some suffix5239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.r.r T2_5.l.l T3_7.r.l T4_2.r.l T5_3.l.l ([0, 867, 395, 867] ++ tail) = some tail from by
      intro tail
      rfl) suffix5239
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_05
