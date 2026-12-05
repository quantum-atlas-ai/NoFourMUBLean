import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell08_11.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_5_6_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.r T3_10.r.r T4_5.r.r T5_6.r.l suffix3084 = some suffix3085 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.r T3_10.r.r T4_5.r.r T5_6.r.l ([819228528166770362] ++ tail) = some tail from by
      intro tail
      rfl) suffix3085
  | decide +kernel

theorem ok_root_10_5_6_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.r T3_10.r.r T4_5.r.r T5_6.r.r suffix3085 = some suffix3086 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.r T3_10.r.r T4_5.r.r T5_6.r.r ([305281609366436090] ++ tail) = some tail from by
      intro tail
      rfl) suffix3086
  | decide +kernel

theorem ok_root_10_5_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.r.v).add T5_6.r.v) T1_8.l T2_11.l T3_10.r T4_5.r T5_6.r suffix2721 = some suffix3086 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.l T2_11.l T3_10.r T4_5.r T5_6.r suffix2722 = some suffix3086
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2822)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2767)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2767)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2746)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2737)
            · exact ok_root_10_5_6_b7_b0
            · exact ok_root_10_5_6_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2757)
            · exact ok_root_10_5_6_b7_b2
            · exact ok_root_10_5_6_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2767)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2767)
            · exact ok_root_10_5_6_b7_b4
            · exact ok_root_10_5_6_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2767)
            · exact ok_root_10_5_6_b7_b6
            · exact ok_root_10_5_6_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2821)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2790)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2777)
            · exact ok_root_10_5_6_b7_b8
            · exact ok_root_10_5_6_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2801)
            · exact ok_root_10_5_6_b7_b10
            · exact ok_root_10_5_6_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2821)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2821)
            · exact ok_root_10_5_6_b7_b12
            · exact ok_root_10_5_6_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2821)
            · exact ok_root_10_5_6_b7_b14
            · exact ok_root_10_5_6_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2954)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2950)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2886)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2855)
            · exact ok_root_10_5_6_b7_b16
            · exact ok_root_10_5_6_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2918)
            · exact ok_root_10_5_6_b7_b18
            · exact ok_root_10_5_6_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2952)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2951)
            · exact ok_root_10_5_6_b7_b20
            · exact ok_root_10_5_6_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2953)
            · exact ok_root_10_5_6_b7_b22
            · exact ok_root_10_5_6_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3082)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3018)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2985)
            · exact ok_root_10_5_6_b7_b24
            · exact ok_root_10_5_6_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3049)
            · exact ok_root_10_5_6_b7_b26
            · exact ok_root_10_5_6_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3084)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3083)
            · exact ok_root_10_5_6_b7_b28
            · exact ok_root_10_5_6_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3085)
            · exact ok_root_10_5_6_b7_b30
            · exact ok_root_10_5_6_b7_b31

theorem ok_root_10_5_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_6.l.v) T1_8.l T2_11.r T3_10.l T4_5.l T5_6.l suffix3086 = some suffix3087 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_6.l.v) T1_8.l T2_11.r T3_10.l T4_5.l T5_6.l ([3155267171808968710] ++ tail) = some tail from by
      intro tail
      rfl) suffix3087
  | decide +kernel

theorem ok_root_10_5_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_6.r.v) T1_8.l T2_11.r T3_10.l T4_5.l T5_6.r suffix3087 = some suffix3119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_6.r.v) T1_8.l T2_11.r T3_10.l T4_5.l T5_6.r ([0, 3745389093640486918, 4033197764493250598, 1, 2633078798850727942, 3798816829305982982, 3862535511747960838, 4114218577035743358, 1, 2587752411248623622, 2903611087337422854, 0, 887, 887, 887, 887, 887, 887, 1027, 887, 887, 887, 887, 887, 887, 887, 887, 1027, 1027, 887, 887, 2570415233929846790] ++ tail) = some tail from by
      intro tail
      rfl) suffix3119
  | decide +kernel

theorem ok_root_10_5_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.r.v).add T5_6.l.v) T1_8.l T2_11.r T3_10.l T4_5.r T5_6.l suffix3119 = some suffix3122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.r.v).add T5_6.l.v) T1_8.l T2_11.r T3_10.l T4_5.r T5_6.l ([0, 3138303836576481286, 3400189784623243270] ++ tail) = some tail from by
      intro tail
      rfl) suffix3122
  | decide +kernel

theorem ok_root_10_5_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.r.v).add T5_6.r.v) T1_8.l T2_11.r T3_10.l T4_5.r T5_6.r suffix3122 = some suffix3308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.r.v).add T5_6.r.v) T1_8.l T2_11.r T3_10.l T4_5.r T5_6.r ([0, 4159984442452447238, 4096371184101233158, 4412405940767166814, 3916314764648649802, 2984970601252020230, 0, 415, 415, 887, 415, 415, 415, 887, 887, 415, 415, 1027, 1027, 887, 3273869454225072134, 0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 1027, 415, 415, 415, 1027, 415, 1027, 415, 4178174968695157070, 2796479436924928006, 4313230034766237702, 0, 1027, 1027, 415, 415, 887, 415, 415, 415, 1027, 1027, 1027, 1027, 1027, 1027, 1027, 1027, 1027, 1027, 415, 1027, 1027, 415, 415, 1027, 1027, 1027, 1027, 1027, 1027, 1027, 1027, 4610797497516970334, 0, 415, 415, 415, 415, 415, 415, 415, 415, 1027, 1027, 415, 1027, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 4610036747450028718, 1027, 4610063127071994654, 4411526314331214946, 1027, 415, 1027, 415, 3066211238693289990, 0, 887, 415, 415, 415, 887, 887, 415, 415, 1027, 887, 1027, 415, 887, 887, 887, 887, 887, 887, 415, 415, 887, 887, 415, 415, 1027, 1027, 1027, 1027, 887, 887, 887, 887, 3301137118689763470, 0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 1027, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 1027, 415, 415, 415, 1027, 415, 415, 415, 4088050190828351494, 4268444872752804230, 2651941873209450502, 3102890954376478726, 2769712701929087126] ++ tail) = some tail from by
      intro tail
      rfl) suffix3308
  | decide +kernel

theorem ok_root_10_5_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_5.l.v).add T5_6.l.v) T1_8.l T2_11.r T3_10.r T4_5.l T5_6.l suffix3308 = some suffix3308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_5.l.v).add T5_6.l.v) T1_8.l T2_11.r T3_10.r T4_5.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3308
  | decide +kernel

theorem ok_root_10_5_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_5.l.v).add T5_6.r.v) T1_8.l T2_11.r T3_10.r T4_5.l T5_6.r suffix3308 = some suffix3311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_5.l.v).add T5_6.r.v) T1_8.l T2_11.r T3_10.r T4_5.l T5_6.r ([0, 1, 611243792832118790] ++ tail) = some tail from by
      intro tail
      rfl) suffix3311
  | decide +kernel

theorem ok_root_10_5_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_5.r.v).add T5_6.l.v) T1_8.l T2_11.r T3_10.r T4_5.r T5_6.l suffix3311 = some suffix3312 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_5.r.v).add T5_6.l.v) T1_8.l T2_11.r T3_10.r T4_5.r T5_6.l ([2588740721660526598] ++ tail) = some tail from by
      intro tail
      rfl) suffix3312
  | decide +kernel

theorem ok_root_10_5_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_5.r.v).add T5_6.r.v) T1_8.l T2_11.r T3_10.r T4_5.r T5_6.r suffix3312 = some suffix3391 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_5.r.v).add T5_6.r.v) T1_8.l T2_11.r T3_10.r T4_5.r T5_6.r ([0, 1796503140102569990, 342245602255155206, 1733883238229721502, 0, 415, 415, 415, 415, 415, 887, 415, 1778734782754410502, 0, 887, 887, 887, 415, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 415, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 1742890145108177606, 0, 415, 415, 415, 415, 887, 415, 887, 415, 887, 415, 1027, 415, 887, 887, 415, 415, 415, 415, 887, 415, 887, 415, 887, 415, 1027, 415, 887, 887, 1027, 415, 287488178082805002, 837586540870759562, 287698734408529642, 1071819466821201926, 1134904556165436158, 360038335630013714] ++ tail) = some tail from by
      intro tail
      rfl) suffix3391
  | decide +kernel

theorem ok_root_10_5_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_6.l.v) T1_8.r T2_11.l T3_10.l T4_5.l T5_6.l suffix3391 = some suffix3493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_6.l.v) T1_8.r T2_11.l T3_10.l T4_5.l T5_6.l ([0, 1, 3952061992353906694, 3943951658800095238, 0, 4547153478526751030, 4501501756173193998, 21, 779, 4133301175842816006, 779, 779, 779, 4537926377080598982, 4546942372352782918, 1, 4322272297991589894, 4088502613674475526, 4529556782498533382, 4465455366934672198, 21, 4187362023577772038, 4583076722530177230, 21, 779, 4501888783926702590, 4510913575275139702, 4385349149655846918, 4592642421649117190, 1, 0, 1367, 1367, 1367, 1367, 1367, 1367, 1367, 1367, 1, 1367, 1367, 1367, 1367, 1367, 1367, 3237162696879529990, 0, 3372535014752280582, 779, 779, 779, 1367, 779, 779, 779, 1, 1367, 3426780563084697606, 779, 1, 1367, 1, 779, 3426613403142094854, 779, 779, 779, 1, 779, 779, 779, 1, 1367, 3467365753351602182, 779, 1367, 2823666858726383622, 779, 3682268037871370246, 4024832069146533894, 1, 3182970319931727878, 4087073266942148614, 4609886836235309134, 4608604849066037310, 0, 4608846475494691598, 779, 1367, 779, 3620136550540312582, 3746448463267348486, 1367, 779, 779, 2850468614386909190, 2895812310439280646, 3790363267761307654, 4178024884986036230, 3137578133631696902, 3318157421744406534] ++ tail) = some tail from by
      intro tail
      rfl) suffix3493
  | decide +kernel

theorem ok_root_10_5_6_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.l T3_10.l.l T4_5.l.l T5_6.r.l suffix3494 = some suffix3527 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.l T3_10.l.l T4_5.l.l T5_6.r.l ([0, 4329652341406962778, 4085947539428218466, 4266681051255936202, 4050024261081896610, 1367, 4166691481735665050, 1367, 1367, 4537328243295998590, 4329599487589749922, 4528338636160127734, 4275617821695677698, 1, 4428705291034546910, 1367, 611, 4320592382765569170, 4076874386664068762, 4266637096535463154, 4040964302440502978, 4401718877567013558, 4175593127874139634, 1367, 611, 611, 611, 611, 611, 611, 611, 611, 611] ++ tail) = some tail from by
      intro tail
      rfl) suffix3527
  | decide +kernel

theorem ok_root_10_5_6_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.l T3_10.l.l T4_5.l.l T5_6.r.r suffix3527 = some suffix3528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.l T3_10.l.l T4_5.l.l T5_6.r.r ([4201867204477703386] ++ tail) = some tail from by
      intro tail
      rfl) suffix3528
  | decide +kernel

theorem ok_root_10_5_6_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.l T3_10.l.l T4_5.l.r T5_6.r.l suffix3528 = some suffix3561 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.l T3_10.l.l T4_5.l.r T5_6.r.l ([0, 4212699368181994810, 4014092178052617946, 779, 779, 779, 779, 779, 779, 4474321777320792966, 4221627359716971874, 4411288905953842186, 4176644097001395642, 4528769644450034030, 4374829109394543626, 779, 779, 4221680213475464530, 4014048231930468082, 779, 779, 779, 779, 779, 779, 611, 611, 4420304944184169490, 4185633738379498954, 611, 611, 779, 611] ++ tail) = some tail from by
      intro tail
      rfl) suffix3561
  | decide +kernel

theorem ok_root_10_5_6_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.l T3_10.l.l T4_5.l.r T5_6.r.r suffix3561 = some suffix3594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.l T3_10.l.l T4_5.l.r T5_6.r.r ([0, 3860595793878587418, 3761208601633364250, 3842678135136983090, 3743299747583105314, 3815190379146254482, 3643596016432716314, 779, 3625757505306499618, 4041087353219978962, 3914656547241727994, 4005120103023646474, 3887714097076115474, 887, 3851254326177568866, 887, 887, 3860543043090257978, 3761129462591134018, 3842634180433287242, 3734222205362379074, 3824109643240577218, 3652480087598570074, 779, 779, 611, 3905587792524089370, 4005084944396195618, 3878645350940022834, 611, 611, 611, 3833292686945687746] ++ tail) = some tail from by
      intro tail
      rfl) suffix3594
  | decide +kernel

theorem ok_root_10_5_6_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.l T3_10.l.r T4_5.l.l T5_6.r.l suffix3594 = some suffix3627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.l T3_10.l.r T4_5.l.l T5_6.r.l ([0, 1367, 1367, 1367, 1367, 1367, 1367, 1367, 1367, 1367, 1367, 1367, 1367, 1367, 1367, 1367, 887, 1367, 1367, 1367, 1367, 1367, 1367, 1367, 1367, 611, 611, 611, 611, 1367, 1367, 1367, 611] ++ tail) = some tail from by
      intro tail
      rfl) suffix3627
  | decide +kernel

theorem ok_root_10_5_6_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.l T3_10.l.r T4_5.l.l T5_6.r.r suffix3627 = some suffix3660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.l T3_10.l.r T4_5.l.l T5_6.r.r ([0, 3062455468162922714, 2729188687740979882, 1367, 2837275138885294818, 1367, 1756410447010999178, 887, 1801446417506397162, 3958796012885431354, 3125505923075545298, 887, 1823966404284818122, 1367, 1657331444380527058, 887, 887, 3044440987973646642, 17, 1367, 2819260688794336002, 1367, 17, 1367, 1873503985699040250, 611, 3107491434296334642, 611, 611, 1367, 1801446580765739562, 611, 1367] ++ tail) = some tail from by
      intro tail
      rfl) suffix3660
  | decide +kernel

theorem ok_root_10_5_6_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.l T3_10.l.r T4_5.l.r T5_6.r.l suffix3660 = some suffix3693 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.l T3_10.l.r T4_5.l.r T5_6.r.l ([0, 779, 779, 779, 779, 779, 779, 779, 779, 1367, 887, 779, 779, 887, 887, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 611, 611, 779, 611, 1367, 611, 779, 779] ++ tail) = some tail from by
      intro tail
      rfl) suffix3693
  | decide +kernel

theorem ok_root_10_5_6_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.l T3_10.l.r T4_5.l.r T5_6.r.r suffix3693 = some suffix3726 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.l T3_10.l.r T4_5.l.r T5_6.r.r ([0, 779, 887, 779, 779, 779, 887, 779, 779, 887, 887, 779, 887, 887, 887, 779, 779, 779, 2909332724257700682, 779, 779, 779, 1367, 779, 779, 611, 611, 611, 611, 611, 611, 611, 779] ++ tail) = some tail from by
      intro tail
      rfl) suffix3726
  | decide +kernel

theorem ok_root_10_5_6_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.r T3_10.l.l T4_5.l.l T5_6.r.l suffix3726 = some suffix3727 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.r T3_10.l.l T4_5.l.l T5_6.r.l ([4041958363696750598] ++ tail) = some tail from by
      intro tail
      rfl) suffix3727
  | decide +kernel

theorem ok_root_10_5_6_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.r T3_10.l.l T4_5.l.l T5_6.r.r suffix3727 = some suffix3728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.r T3_10.l.l T4_5.l.l T5_6.r.r ([4194034325832298998] ++ tail) = some tail from by
      intro tail
      rfl) suffix3728
  | decide +kernel

theorem ok_root_10_5_6_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.r T3_10.l.l T4_5.l.r T5_6.r.l suffix3728 = some suffix3761 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.r T3_10.l.l T4_5.l.r T5_6.r.l ([0, 4555791242100929046, 4465208973494064062, 4555791242042135182, 4402176119315371066, 4475245349325877254, 611, 4583384585517609054, 4546643305479385710, 4574157484046323950, 4591723282159514174, 4574148687902904686, 4582716082854392494, 4160226171127103494, 611, 4313427843377664006, 4547188662840242382, 611, 611, 4528778440303866550, 611, 611, 611, 611, 611, 611, 611, 4547144682240881046, 611, 611, 611, 611, 611] ++ tail) = some tail from by
      intro tail
      rfl) suffix3761
  | decide +kernel

theorem ok_root_10_5_6_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.r T3_10.l.l T4_5.l.r T5_6.r.r suffix3761 = some suffix3794 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.r T3_10.l.l T4_5.l.r T5_6.r.r ([0, 4239597734862001522, 4086114519066089154, 4194596897148638658, 727, 611, 4085947487913776770, 887, 727, 4483170561136006102, 4275608913950283106, 4420128919462614082, 727, 611, 4383739500178707522, 1027, 727, 611, 611, 611, 727, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611] ++ tail) = some tail from by
      intro tail
      rfl) suffix3794
  | decide +kernel

theorem ok_root_10_5_6_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.r T3_10.l.r T4_5.l.l T5_6.r.l suffix3794 = some suffix3820 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.r T3_10.l.r T4_5.l.l T5_6.r.l ([0, 1, 1, 1367, 611, 1367, 1367, 1367, 1, 1, 611, 1, 611, 611, 611, 611, 1367, 611, 611, 611, 611, 611, 611, 611, 611, 611] ++ tail) = some tail from by
      intro tail
      rfl) suffix3820
  | decide +kernel

theorem ok_root_10_5_6_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.r T3_10.l.r T4_5.l.l T5_6.r.r suffix3820 = some suffix3852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.r T3_10.l.r T4_5.l.l T5_6.r.r ([0, 4059533267102896190, 3940851983061374050, 611, 1644570326860202558, 2110132905583730694, 1396378328460215386, 887, 887, 1, 3978477269886488710, 611, 1559648446185935438, 1, 2444397573447565318, 2002231395512836102, 611, 611, 611, 611, 611, 1648324726296872330, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611] ++ tail) = some tail from by
      intro tail
      rfl) suffix3852
  | decide +kernel

theorem ok_root_10_5_6_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.r T3_10.l.r T4_5.l.r T5_6.r.l suffix3852 = some suffix3885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.r T3_10.l.r T4_5.l.r T5_6.r.l ([0, 1367, 611, 3728187971989970950, 887, 1367, 887, 887, 887, 1, 611, 3557174219682627590, 887, 1, 887, 2787427367841857542, 887, 611, 611, 611, 611, 611, 611, 1367, 611, 611, 611, 611, 611, 611, 611, 611, 611] ++ tail) = some tail from by
      intro tail
      rfl) suffix3885
  | decide +kernel

theorem ok_root_10_5_6_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.r T3_10.l.r T4_5.l.r T5_6.r.r suffix3885 = some suffix3918 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.r T3_10.l.r T4_5.l.r T5_6.r.r ([0, 611, 887, 887, 887, 887, 887, 887, 887, 611, 611, 611, 887, 611, 887, 887, 887, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611] ++ tail) = some tail from by
      intro tail
      rfl) suffix3918
  | decide +kernel

theorem ok_root_10_5_6_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.l T3_10.l.l T4_5.l.l T5_6.r.l suffix3918 = some suffix3919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.l T3_10.l.l T4_5.l.l T5_6.r.l ([4518060402437370246] ++ tail) = some tail from by
      intro tail
      rfl) suffix3919
  | decide +kernel

theorem ok_root_10_5_6_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.l T3_10.l.l T4_5.l.l T5_6.r.r suffix3919 = some suffix3920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.l T3_10.l.l T4_5.l.l T5_6.r.r ([3949665229994546706] ++ tail) = some tail from by
      intro tail
      rfl) suffix3920
  | decide +kernel

theorem ok_root_10_5_6_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.l T3_10.l.l T4_5.l.r T5_6.r.l suffix3920 = some suffix3948 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.l T3_10.l.l T4_5.l.r T5_6.r.l ([0, 4212646660276229482, 4004997077972031242, 21, 3978081007461996338, 4473961189214270438, 611, 779, 779, 611, 611, 4420304987075122210, 611, 611, 611, 611, 611, 3995937136518895402, 21, 4455876421943866402, 611, 779, 611, 611, 611, 611, 611, 611] ++ tail) = some tail from by
      intro tail
      rfl) suffix3948
  | decide +kernel

theorem ok_root_10_5_6_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.l T3_10.l.l T4_5.l.r T5_6.r.r suffix3948 = some suffix3980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.l T3_10.l.l T4_5.l.r T5_6.r.r ([0, 3860472708705818714, 17, 3833574238980151402, 3734143066311760226, 611, 17, 779, 3634527244459711130, 611, 611, 611, 3878592600151693394, 611, 611, 611, 611, 17, 3833503904595712130, 17, 611, 17, 3815067259504695634, 17, 611, 611, 611, 611, 611, 611, 611, 611] ++ tail) = some tail from by
      intro tail
      rfl) suffix3980
  | decide +kernel

theorem ok_root_10_5_6_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.l T3_10.l.r T4_5.l.l T5_6.r.l suffix3980 = some suffix4009 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.l T3_10.l.r T4_5.l.l T5_6.r.l ([0, 4086642507810783238, 3841578916381357426, 1367, 611, 1367, 1367, 1367, 1367, 611, 611, 611, 611, 1367, 611, 611, 611, 17, 4607892447420330830, 611, 2053647979535980098, 4607742437417054642, 4233389751110701778, 611, 611, 611, 611, 611, 611] ++ tail) = some tail from by
      intro tail
      rfl) suffix4009
  | decide +kernel

theorem ok_root_10_5_6_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.l T3_10.l.r T4_5.l.l T5_6.r.r suffix4009 = some suffix4039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.l T3_10.l.r T4_5.l.l T5_6.r.r ([0, 17, 611, 17, 17, 17, 1367, 17, 611, 611, 611, 611, 611, 17, 611, 611, 17, 611, 17, 17, 3485792526780372222, 17, 611, 611, 611, 611, 611, 611, 611, 611] ++ tail) = some tail from by
      intro tail
      rfl) suffix4039
  | decide +kernel

theorem ok_root_10_5_6_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.l T3_10.l.r T4_5.l.r T5_6.r.l suffix4039 = some suffix4072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.l T3_10.l.r T4_5.l.r T5_6.r.l ([0, 779, 611, 779, 779, 779, 779, 779, 779, 611, 611, 611, 611, 611, 611, 779, 611, 4608283568528737426, 611, 779, 779, 4608234713548944210, 1367, 779, 779, 611, 611, 611, 611, 611, 611, 611, 611] ++ tail) = some tail from by
      intro tail
      rfl) suffix4072
  | decide +kernel

theorem ok_root_10_5_6_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.l T3_10.l.r T4_5.l.r T5_6.r.r suffix4072 = some suffix4105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.l T3_10.l.r T4_5.l.r T5_6.r.r ([0, 611, 2873303867067349858, 779, 779, 779, 1936554268745944198, 779, 779, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 779, 611, 17, 779, 779, 611, 611, 611, 611, 611, 611, 611, 611] ++ tail) = some tail from by
      intro tail
      rfl) suffix4105
  | decide +kernel

theorem ok_root_10_5_6_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.r T3_10.l.l T4_5.l.l T5_6.r.l suffix4105 = some suffix4106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.r T3_10.l.l T4_5.l.l T5_6.r.l ([4240002509526089734] ++ tail) = some tail from by
      intro tail
      rfl) suffix4106
  | decide +kernel

theorem ok_root_10_5_6_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.r T3_10.l.l T4_5.l.l T5_6.r.r suffix4106 = some suffix4107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.r T3_10.l.l T4_5.l.l T5_6.r.r ([4310859635147502246] ++ tail) = some tail from by
      intro tail
      rfl) suffix4107
  | decide +kernel

theorem ok_root_10_5_6_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.r T3_10.l.l T4_5.l.r T5_6.r.l suffix4107 = some suffix4131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.r T3_10.l.l T4_5.l.r T5_6.r.l ([0, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611] ++ tail) = some tail from by
      intro tail
      rfl) suffix4131
  | decide +kernel

theorem ok_root_10_5_6_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.r T3_10.l.l T4_5.l.r T5_6.r.r suffix4131 = some suffix4164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.r T3_10.l.l T4_5.l.r T5_6.r.r ([0, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611] ++ tail) = some tail from by
      intro tail
      rfl) suffix4164
  | decide +kernel

theorem ok_root_10_5_6_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.r T3_10.l.r T4_5.l.l T5_6.r.l suffix4164 = some suffix4187 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.r T3_10.l.r T4_5.l.l T5_6.r.l ([0, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611] ++ tail) = some tail from by
      intro tail
      rfl) suffix4187
  | decide +kernel

theorem ok_root_10_5_6_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.r T3_10.l.r T4_5.l.l T5_6.r.r suffix4187 = some suffix4220 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.r T3_10.l.r T4_5.l.l T5_6.r.r ([0, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611] ++ tail) = some tail from by
      intro tail
      rfl) suffix4220
  | decide +kernel

theorem ok_root_10_5_6_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.r T3_10.l.r T4_5.l.r T5_6.r.l suffix4220 = some suffix4253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.r T3_10.l.r T4_5.l.r T5_6.r.l ([0, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611] ++ tail) = some tail from by
      intro tail
      rfl) suffix4253
  | decide +kernel

theorem ok_root_10_5_6_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.r T3_10.l.r T4_5.l.r T5_6.r.r suffix4253 = some suffix4286 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.r T3_10.l.r T4_5.l.r T5_6.r.r ([0, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611] ++ tail) = some tail from by
      intro tail
      rfl) suffix4286
  | decide +kernel

theorem ok_root_10_5_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_6.r.v) T1_8.r T2_11.l T3_10.l T4_5.l T5_6.r suffix3493 = some suffix4286 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_11.l T3_10.l T4_5.l T5_6.r suffix3494 = some suffix4286
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3918)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3726)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3594)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3528)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3527)
            · exact ok_root_10_5_6_b17_b0
            · exact ok_root_10_5_6_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3561)
            · exact ok_root_10_5_6_b17_b2
            · exact ok_root_10_5_6_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3660)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3627)
            · exact ok_root_10_5_6_b17_b4
            · exact ok_root_10_5_6_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3693)
            · exact ok_root_10_5_6_b17_b6
            · exact ok_root_10_5_6_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3794)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3728)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3727)
            · exact ok_root_10_5_6_b17_b8
            · exact ok_root_10_5_6_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3761)
            · exact ok_root_10_5_6_b17_b10
            · exact ok_root_10_5_6_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3852)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3820)
            · exact ok_root_10_5_6_b17_b12
            · exact ok_root_10_5_6_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3885)
            · exact ok_root_10_5_6_b17_b14
            · exact ok_root_10_5_6_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4105)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3980)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3920)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3919)
            · exact ok_root_10_5_6_b17_b16
            · exact ok_root_10_5_6_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3948)
            · exact ok_root_10_5_6_b17_b18
            · exact ok_root_10_5_6_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4039)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4009)
            · exact ok_root_10_5_6_b17_b20
            · exact ok_root_10_5_6_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4072)
            · exact ok_root_10_5_6_b17_b22
            · exact ok_root_10_5_6_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4164)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4107)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4106)
            · exact ok_root_10_5_6_b17_b24
            · exact ok_root_10_5_6_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4131)
            · exact ok_root_10_5_6_b17_b26
            · exact ok_root_10_5_6_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4220)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4187)
            · exact ok_root_10_5_6_b17_b28
            · exact ok_root_10_5_6_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4253)
            · exact ok_root_10_5_6_b17_b30
            · exact ok_root_10_5_6_b17_b31

theorem ok_root_10_5_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_6.l.v) T1_8.r T2_11.l T3_10.l T4_5.r T5_6.l suffix4286 = some suffix4365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_6.l.v) T1_8.r T2_11.l T3_10.l T4_5.r T5_6.l ([0, 0, 779, 779, 779, 779, 779, 779, 4573981562227471046, 4592022340342125374, 4277803443031121926, 779, 779, 779, 779, 21, 779, 779, 4610620596504745162, 3539686276857282566, 0, 779, 779, 779, 779, 779, 779, 779, 779, 3539564059007344646, 779, 3683916732736348166, 779, 2796733118787985502, 779, 2787725782052290878, 779, 779, 779, 779, 779, 779, 779, 3584670441062514694, 779, 779, 779, 779, 0, 779, 779, 779, 779, 779, 4071199963740381654, 779, 779, 779, 779, 779, 779, 4592782841209499654, 4547957572867109558, 3444847385998786566, 3494791077731394158, 4610282256178295558, 0, 779, 779, 779, 779, 779, 779, 779, 779, 3638905041666319802, 4520733879712178454, 3647755530399129606, 3445136926194418630] ++ tail) = some tail from by
      intro tail
      rfl) suffix4365
  | decide +kernel

theorem ok_root_10_5_6_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.l T3_10.l.l T4_5.r.l T5_6.r.l suffix4366 = some suffix4399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.l T3_10.l.l T4_5.r.l T5_6.r.l ([0, 779, 779, 779, 779, 779, 779, 779, 779, 4357280826036065418, 4131652038184408586, 4303272754699834618, 1399, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 4375312868187313290, 4149666479593231890, 4330320792182068466, 779, 779, 779, 779, 779] ++ tail) = some tail from by
      intro tail
      rfl) suffix4399
  | decide +kernel

theorem ok_root_10_5_6_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.l T3_10.l.l T4_5.r.l T5_6.r.r suffix4399 = some suffix4432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.l T3_10.l.l T4_5.r.l T5_6.r.r ([0, 779, 3725382097431435562, 415, 415, 779, 779, 415, 415, 3969152844245767994, 3851751253524617266, 415, 415, 779, 415, 415, 415, 779, 3716304555210709314, 779, 3698386896477493578, 779, 779, 779, 779, 3978133689547626314, 727, 3951191230783690618, 3833763251808639082, 779, 779, 779, 779] ++ tail) = some tail from by
      intro tail
      rfl) suffix4432
  | decide +kernel

theorem ok_root_10_5_6_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.l T3_10.l.l T4_5.r.r T5_6.r.l suffix4432 = some suffix4461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.l T3_10.l.l T4_5.r.r T5_6.r.l ([0, 779, 779, 3888404615552571330, 779, 779, 779, 779, 1399, 1399, 4240318987990209970, 1399, 779, 415, 1399, 415, 779, 779, 779, 779, 779, 779, 4303360706872350034, 1399, 4068821459567384274, 779, 779, 779, 779] ++ tail) = some tail from by
      intro tail
      rfl) suffix4461
  | decide +kernel

theorem ok_root_10_5_6_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.l T3_10.l.l T4_5.r.r T5_6.r.r suffix4461 = some suffix4494 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.l T3_10.l.l T4_5.r.r T5_6.r.r ([0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 779, 3680478033828911442, 3770967909153642658, 3671567574350436698, 779, 779, 779, 779, 3933255971274495906, 3815828000897767554, 3915320703166977994, 3788894338226854042, 779, 415, 779, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix4494
  | decide +kernel

theorem ok_root_10_5_6_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.l T3_10.l.r T4_5.r.l T5_6.r.l suffix4494 = some suffix4527 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.l T3_10.l.r T4_5.r.l T5_6.r.l ([0, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779] ++ tail) = some tail from by
      intro tail
      rfl) suffix4527
  | decide +kernel

theorem ok_root_10_5_6_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.l T3_10.l.r T4_5.r.l T5_6.r.r suffix4527 = some suffix4560 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.l T3_10.l.r T4_5.r.l T5_6.r.r ([0, 779, 779, 415, 415, 779, 779, 779, 415, 779, 415, 415, 415, 779, 779, 415, 415, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779] ++ tail) = some tail from by
      intro tail
      rfl) suffix4560
  | decide +kernel

theorem ok_root_10_5_6_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.l T3_10.l.r T4_5.r.r T5_6.r.l suffix4560 = some suffix4593 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.l T3_10.l.r T4_5.r.r T5_6.r.l ([0, 779, 779, 779, 779, 779, 779, 779, 779, 779, 415, 779, 415, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779] ++ tail) = some tail from by
      intro tail
      rfl) suffix4593
  | decide +kernel

theorem ok_root_10_5_6_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.l T3_10.l.r T4_5.r.r T5_6.r.r suffix4593 = some suffix4626 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.l T3_10.l.r T4_5.r.r T5_6.r.r ([0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 779, 779, 779, 415, 779, 779, 779, 779, 779, 415, 415, 415, 779, 415, 779, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix4626
  | decide +kernel

theorem ok_root_10_5_6_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.r T3_10.l.l T4_5.r.l T5_6.r.l suffix4626 = some suffix4659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.r T3_10.l.l T4_5.r.l T5_6.r.l ([0, 4564816033415746302, 4348159260484441258, 1399, 1399, 4610432554280259846, 4582716082862691062, 1399, 1399, 4574148687835730406, 4582724878884434718, 4592171882362671710, 1399, 4493677518809419782, 4583235051952877910, 1399, 1399, 4537812027753730846, 4375198493300495530, 4555870406635991934, 1399, 4610458951031869734, 4582724878859293470, 1399, 779, 4547153478258348550, 4555729669315449654, 4565194264954565238, 4564772052858344342, 4538775139114520582, 611, 4610903118917005430, 1399] ++ tail) = some tail from by
      intro tail
      rfl) suffix4659
  | decide +kernel

theorem ok_root_10_5_6_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.r T3_10.l.l T4_5.r.l T5_6.r.r suffix4659 = some suffix4692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.r T3_10.l.l T4_5.r.l T5_6.r.r ([0, 4149604838340040202, 727, 415, 415, 887, 415, 415, 415, 727, 727, 4321102409653818634, 415, 1027, 727, 415, 415, 727, 727, 4131634428776552026, 727, 611, 727, 779, 727, 727, 727, 727, 727, 611, 611, 727, 727] ++ tail) = some tail from by
      intro tail
      rfl) suffix4692
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_11
