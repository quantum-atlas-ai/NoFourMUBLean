import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_08.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_10_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.l.v).add T4_10.r.v).add T5_0.r.v) T1_6.r T2_8.r T3_1.l T4_10.r T5_0.r suffix2292 = some suffix2341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.l.v).add T4_10.r.v).add T5_0.r.v) T1_6.r T2_8.r T3_1.l T4_10.r T5_0.r ([0, 581664336682941090, 528435071238011138, 17, 1859993876752656226, 17, 17, 590917396936522674, 546713000178874858, 879645043684539010, 1224984484147321802, 0, 547, 547, 17, 547, 547, 547, 547, 547, 547, 547, 17, 17, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 17, 547, 547, 547, 547, 547, 17, 2949863933671791062, 194618625565391818, 17, 869200461418675194, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2341
  | decide +kernel

theorem ok_root_1_10_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.l.v).add T5_0.l.v) T1_6.r T2_8.r T3_1.r T4_10.l T5_0.l suffix2341 = some suffix2348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.l.v).add T5_0.l.v) T1_6.r T2_8.r T3_1.r T4_10.l T5_0.l ([0, 17, 17, 1999604792395066186, 2188755976534944578, 2981390447035693730, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2348
  | decide +kernel

theorem ok_root_1_10_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.l.v).add T5_0.r.v) T1_6.r T2_8.r T3_1.r T4_10.l T5_0.r suffix2348 = some suffix2528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.l.v).add T5_0.r.v) T1_6.r T2_8.r T3_1.r T4_10.l T5_0.r ([0, 1423144117762590842, 932647917782987882, 1855489690219186442, 1567259640712033762, 3071463320530051934, 17, 3188556592586360170, 923244696681023658, 1549245035842316618, 0, 1459172485141548286, 1188956430399868022, 1603287724673060070, 547, 2386914815430085646, 2513015776862153530, 17, 2585073379397725002, 1369100475473030398, 17, 1531230113505610982, 17, 1612294915371273550, 547, 835, 547, 2576066119971347526, 2747203094831758218, 2612094925529939006, 547, 9, 1540237312802155846, 1792438986231106902, 547, 9, 2540037262889995326, 17, 2585073259104996406, 0, 547, 547, 547, 547, 2792239409084143946, 547, 547, 547, 1031330434935925886, 547, 547, 547, 2458972564212591394, 2702167450963622162, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 2702167072847010674, 547, 547, 547, 0, 835, 547, 835, 547, 835, 547, 547, 17, 547, 547, 17, 835, 547, 835, 547, 835, 547, 835, 547, 17, 547, 835, 547, 17, 547, 547, 0, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 3260614006259964178, 3841702422615577874, 3233592245073328522, 2985895025916756638, 1756410507065125698, 0, 1387114865384205550, 547, 2458972529827736346, 1378107666188045638, 959281637049642206, 547, 547, 2485994007307562022, 2612095054613748546, 2531030003514166310, 547, 1576266066846305622, 1315057228472061238, 2449965158765857798, 2035633683718802250, 0, 547, 547, 547, 547, 17, 547, 547, 17, 547, 547, 547, 547, 547, 547, 547, 547, 17, 547, 17, 547, 17, 547, 547, 3017419643637455106, 17, 3071462649931708834] ++ tail) = some tail from by
      intro tail
      rfl) suffix2528
  | decide +kernel

theorem ok_root_1_10_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_0.l.v) T1_6.r T2_8.r T3_1.r T4_10.r T5_0.l suffix2528 = some suffix2529 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_0.l.v) T1_6.r T2_8.r T3_1.r T4_10.r T5_0.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2529
  | decide +kernel

theorem ok_root_1_10_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_0.r.v) T1_6.r T2_8.r T3_1.r T4_10.r T5_0.r suffix2529 = some suffix2597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_0.r.v) T1_6.r T2_8.r T3_1.r T4_10.r T5_0.r ([0, 17, 2071662729779603274, 17, 17, 17, 0, 547, 835, 835, 547, 835, 835, 547, 835, 547, 0, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 17, 0, 17, 835, 547, 835, 547, 547, 547, 17, 3607391095071540366, 17, 17, 0, 547, 547, 547, 547, 547, 547, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2597
  | decide +kernel

theorem ok_root_1_10_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_8.v).add T3_1.v).add T4_10.v).add T5_0.v) T1_6 T2_8 T3_1 T4_10 T5_0 suffix739 = some suffix2597 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_8 T3_1 T4_10 T5_0 suffix740 = some suffix2597
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix781)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix776)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix766)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix758)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix741)
            · exact ok_root_1_10_0_b0
            · exact ok_root_1_10_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix759)
            · exact ok_root_1_10_0_b2
            · exact ok_root_1_10_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix774)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix767)
            · exact ok_root_1_10_0_b4
            · exact ok_root_1_10_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix775)
            · exact ok_root_1_10_0_b6
            · exact ok_root_1_10_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix779)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix778)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix777)
            · exact ok_root_1_10_0_b8
            · exact ok_root_1_10_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix778)
            · exact ok_root_1_10_0_b10
            · exact ok_root_1_10_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix780)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix779)
            · exact ok_root_1_10_0_b12
            · exact ok_root_1_10_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix780)
            · exact ok_root_1_10_0_b14
            · exact ok_root_1_10_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2164)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1485)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1340)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix902)
            · exact ok_root_1_10_0_b16
            · exact ok_root_1_10_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1349)
            · exact ok_root_1_10_0_b18
            · exact ok_root_1_10_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2049)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1620)
            · exact ok_root_1_10_0_b20
            · exact ok_root_1_10_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2055)
            · exact ok_root_1_10_0_b22
            · exact ok_root_1_10_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2341)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2291)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2165)
            · exact ok_root_1_10_0_b24
            · exact ok_root_1_10_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2292)
            · exact ok_root_1_10_0_b26
            · exact ok_root_1_10_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2528)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2348)
            · exact ok_root_1_10_0_b28
            · exact ok_root_1_10_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2529)
            · exact ok_root_1_10_0_b30
            · exact ok_root_1_10_0_b31

theorem ok_root_1_10_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_1.l.v) T1_6.l T2_8.l T3_1.l T4_10.l T5_1.l suffix2598 = some suffix2599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_1.l.v) T1_6.l T2_8.l T3_1.l T4_10.l T5_1.l ([925198938556854738] ++ tail) = some tail from by
      intro tail
      rfl) suffix2599
  | decide +kernel

theorem ok_root_1_10_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_1.r.v) T1_6.l T2_8.l T3_1.l T4_10.l T5_1.r suffix2599 = some suffix2599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_1.r.v) T1_6.l T2_8.l T3_1.l T4_10.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2599
  | decide +kernel

theorem ok_root_1_10_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_1.l.v) T1_6.l T2_8.l T3_1.l T4_10.r T5_1.l suffix2599 = some suffix2600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_1.l.v) T1_6.l T2_8.l T3_1.l T4_10.r T5_1.l ([1919952697331545154] ++ tail) = some tail from by
      intro tail
      rfl) suffix2600
  | decide +kernel

theorem ok_root_1_10_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_1.r.v) T1_6.l T2_8.l T3_1.l T4_10.r T5_1.r suffix2600 = some suffix2600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_1.r.v) T1_6.l T2_8.l T3_1.l T4_10.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2600
  | decide +kernel

theorem ok_root_1_10_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_10.l.v).add T5_1.l.v) T1_6.l T2_8.l T3_1.r T4_10.l T5_1.l suffix2600 = some suffix2601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_10.l.v).add T5_1.l.v) T1_6.l T2_8.l T3_1.r T4_10.l T5_1.l ([2100896638770065414] ++ tail) = some tail from by
      intro tail
      rfl) suffix2601
  | decide +kernel

theorem ok_root_1_10_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_10.l.v).add T5_1.r.v) T1_6.l T2_8.l T3_1.r T4_10.l T5_1.r suffix2601 = some suffix2601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_10.l.v).add T5_1.r.v) T1_6.l T2_8.l T3_1.r T4_10.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2601
  | decide +kernel

theorem ok_root_1_10_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_10.r.v).add T5_1.l.v) T1_6.l T2_8.l T3_1.r T4_10.r T5_1.l suffix2601 = some suffix2602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_10.r.v).add T5_1.l.v) T1_6.l T2_8.l T3_1.r T4_10.r T5_1.l ([2460736093888655366] ++ tail) = some tail from by
      intro tail
      rfl) suffix2602
  | decide +kernel

theorem ok_root_1_10_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_10.r.v).add T5_1.r.v) T1_6.l T2_8.l T3_1.r T4_10.r T5_1.r suffix2602 = some suffix2602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_10.r.v).add T5_1.r.v) T1_6.l T2_8.l T3_1.r T4_10.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2602
  | decide +kernel

theorem ok_root_1_10_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_10.l.v).add T5_1.l.v) T1_6.l T2_8.r T3_1.l T4_10.l T5_1.l suffix2602 = some suffix2603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_10.l.v).add T5_1.l.v) T1_6.l T2_8.r T3_1.l T4_10.l T5_1.l ([195354778396521490] ++ tail) = some tail from by
      intro tail
      rfl) suffix2603
  | decide +kernel

theorem ok_root_1_10_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_10.l.v).add T5_1.r.v) T1_6.l T2_8.r T3_1.l T4_10.l T5_1.r suffix2603 = some suffix2603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_10.l.v).add T5_1.r.v) T1_6.l T2_8.r T3_1.l T4_10.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2603
  | decide +kernel

theorem ok_root_1_10_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_10.r.v).add T5_1.l.v) T1_6.l T2_8.r T3_1.l T4_10.r T5_1.l suffix2603 = some suffix2604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_10.r.v).add T5_1.l.v) T1_6.l T2_8.r T3_1.l T4_10.r T5_1.l ([1104338744418235682] ++ tail) = some tail from by
      intro tail
      rfl) suffix2604
  | decide +kernel

theorem ok_root_1_10_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_10.r.v).add T5_1.r.v) T1_6.l T2_8.r T3_1.l T4_10.r T5_1.r suffix2604 = some suffix2604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_10.r.v).add T5_1.r.v) T1_6.l T2_8.r T3_1.l T4_10.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2604
  | decide +kernel

theorem ok_root_1_10_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_10.l.v).add T5_1.l.v) T1_6.l T2_8.r T3_1.r T4_10.l T5_1.l suffix2604 = some suffix2605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_10.l.v).add T5_1.l.v) T1_6.l T2_8.r T3_1.r T4_10.l T5_1.l ([1104435966015172710] ++ tail) = some tail from by
      intro tail
      rfl) suffix2605
  | decide +kernel

theorem ok_root_1_10_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_10.l.v).add T5_1.r.v) T1_6.l T2_8.r T3_1.r T4_10.l T5_1.r suffix2605 = some suffix2605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_10.l.v).add T5_1.r.v) T1_6.l T2_8.r T3_1.r T4_10.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2605
  | decide +kernel

theorem ok_root_1_10_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_1.l.v) T1_6.l T2_8.r T3_1.r T4_10.r T5_1.l suffix2605 = some suffix2606 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_1.l.v) T1_6.l T2_8.r T3_1.r T4_10.r T5_1.l ([1945650416217748038] ++ tail) = some tail from by
      intro tail
      rfl) suffix2606
  | decide +kernel

theorem ok_root_1_10_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_1.r.v) T1_6.l T2_8.r T3_1.r T4_10.r T5_1.r suffix2606 = some suffix2606 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_1.r.v) T1_6.l T2_8.r T3_1.r T4_10.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2606
  | decide +kernel

theorem ok_root_1_10_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_1.l.v) T1_6.r T2_8.l T3_1.l T4_10.l T5_1.l suffix2606 = some suffix2691 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_1.l.v) T1_6.r T2_8.l T3_1.l T4_10.l T5_1.l ([0, 782691039524680454, 5, 1354710288703516678, 1642940655954964486, 322888428356105442, 638061194267063570, 728221663325319654, 1469861402247164534, 827937866943296486, 1134191403027395610, 1346169041508610054, 1706474594866557006, 359136869818037666, 449618283931366450, 683343206032602594, 800925425579586658, 0, 547, 864309977416725318, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 945340299368984654, 0, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 1364192682146001054] ++ tail) = some tail from by
      intro tail
      rfl) suffix2691
  | decide +kernel

theorem ok_root_1_10_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_1.r.v) T1_6.r T2_8.l T3_1.l T4_10.l T5_1.r suffix2691 = some suffix2691 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_1.r.v) T1_6.r T2_8.l T3_1.l T4_10.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2691
  | decide +kernel

theorem ok_root_1_10_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_1.l.v) T1_6.r T2_8.l T3_1.l T4_10.r T5_1.l suffix2691 = some suffix2738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_1.l.v) T1_6.r T2_8.l T3_1.l T4_10.r T5_1.l ([0, 5, 5, 2167566993689932838, 5, 5, 2048695372427030734, 998515976188196418, 5, 5, 0, 547, 547, 5, 547, 547, 547, 547, 547, 547, 5, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 1787531089514852638, 0, 5, 5, 547, 547, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2738
  | decide +kernel

theorem ok_root_1_10_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_1.r.v) T1_6.r T2_8.l T3_1.l T4_10.r T5_1.r suffix2738 = some suffix2739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_1.r.v) T1_6.r T2_8.l T3_1.l T4_10.r T5_1.r ([2300119716191720174] ++ tail) = some tail from by
      intro tail
      rfl) suffix2739
  | decide +kernel

theorem ok_root_1_10_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.r.v).add T4_10.l.v).add T5_1.l.v) T1_6.r T2_8.l T3_1.r T4_10.l T5_1.l suffix2739 = some suffix2810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.r.v).add T4_10.l.v).add T5_1.l.v) T1_6.r T2_8.l T3_1.r T4_10.l T5_1.l ([0, 1, 1, 1903354135876571142, 2091007106155520006, 2489450930054651910, 2759702143256281094, 1, 0, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 2291301617329012742, 0, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 2606588878251663366, 3492941078034046982, 3880110157271990278, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2810
  | decide +kernel

theorem ok_root_1_10_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.r.v).add T4_10.l.v).add T5_1.r.v) T1_6.r T2_8.l T3_1.r T4_10.l T5_1.r suffix2810 = some suffix2810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.r.v).add T4_10.l.v).add T5_1.r.v) T1_6.r T2_8.l T3_1.r T4_10.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2810
  | decide +kernel

theorem ok_root_1_10_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.r.v).add T4_10.r.v).add T5_1.l.v) T1_6.r T2_8.l T3_1.r T4_10.r T5_1.l suffix2810 = some suffix2847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.r.v).add T4_10.r.v).add T5_1.l.v) T1_6.r T2_8.l T3_1.r T4_10.r T5_1.l ([0, 2723308299996856326, 2569508828587692038, 2866385806953943046, 3011921365758214150, 0, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 2948915363404652550, 4225096064182514410, 3264185040647405574, 4321269706961141766, 4546159520091734174] ++ tail) = some tail from by
      intro tail
      rfl) suffix2847
  | decide +kernel

theorem ok_root_1_10_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.r.v).add T4_10.r.v).add T5_1.r.v) T1_6.r T2_8.l T3_1.r T4_10.r T5_1.r suffix2847 = some suffix2848 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.r.v).add T4_10.r.v).add T5_1.r.v) T1_6.r T2_8.l T3_1.r T4_10.r T5_1.r ([2975316948406104070] ++ tail) = some tail from by
      intro tail
      rfl) suffix2848
  | decide +kernel

theorem ok_root_1_10_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.l.v).add T4_10.l.v).add T5_1.l.v) T1_6.r T2_8.r T3_1.l T4_10.l T5_1.l suffix2848 = some suffix2985 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.l.v).add T4_10.l.v).add T5_1.l.v) T1_6.r T2_8.r T3_1.l T4_10.l T5_1.l ([0, 7152695445968578, 196163047700559610, 160055558567621794, 581887694636839950, 656050028896318206, 6510546505259162, 6317436433053514, 14831977278470098, 7345960250152802, 7830088502425082, 232420276657190834, 296051616711177770, 0, 547, 305150934575478298, 547, 547, 547, 547, 547, 547, 21, 547, 547, 547, 160688490122573306, 547, 547, 127, 127, 127, 127, 547, 547, 547, 547, 127, 127, 127, 127, 547, 127, 127, 127, 278182920840016646, 0, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 127, 547, 547, 547, 547, 547, 547, 127, 127, 547, 127, 547, 127, 547, 547, 376116420330648374, 21, 6677440235403578, 7284696534587346, 0, 21, 547, 6915029118933018, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 7223605137733122, 0, 547, 7090680228731098, 547, 547, 547, 547, 547, 547, 5999724917996450, 5432592068893726, 5054257191083254, 6017639125973650, 127, 127, 127, 127, 127, 127, 547, 127, 127, 127, 127, 127, 127, 127, 547, 127, 0, 547, 127, 127, 127, 127, 127, 127, 127, 127] ++ tail) = some tail from by
      intro tail
      rfl) suffix2985
  | decide +kernel

theorem ok_root_1_10_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.l.v).add T4_10.l.v).add T5_1.r.v) T1_6.r T2_8.r T3_1.l T4_10.l T5_1.r suffix2985 = some suffix2986 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.l.v).add T4_10.l.v).add T5_1.r.v) T1_6.r T2_8.r T3_1.l T4_10.l T5_1.r ([7549807283303358] ++ tail) = some tail from by
      intro tail
      rfl) suffix2986
  | decide +kernel

theorem ok_root_1_10_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.l.v).add T4_10.r.v).add T5_1.l.v) T1_6.r T2_8.r T3_1.l T4_10.r T5_1.l suffix2986 = some suffix3099 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.l.v).add T4_10.r.v).add T5_1.l.v) T1_6.r T2_8.r T3_1.l T4_10.r T5_1.l ([0, 5, 1518415814288471486, 1061206894984557430, 1289412277899884178, 428648562855770290, 17, 574526666508859442, 656277996700694154, 5, 0, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 5, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 0, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 0, 5, 5, 17, 5, 5, 5, 547, 547, 5, 5, 547, 547, 2127065369909655130, 159509406088690162, 196330250181802058, 528452671540034226, 0, 547, 187049861437192530, 123057933180205994, 5, 547, 547, 547, 547, 17, 5692085025815378, 547, 547, 547, 547, 547, 547, 547, 547, 5770777525591198, 6509854931786466, 17, 69375445904128858, 547, 547, 547, 547, 0, 547, 547, 5, 547, 547, 547, 547, 127, 547, 547, 1819461474955790970, 1495985720546818130] ++ tail) = some tail from by
      intro tail
      rfl) suffix3099
  | decide +kernel

theorem ok_root_1_10_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.l.v).add T4_10.r.v).add T5_1.r.v) T1_6.r T2_8.r T3_1.l T4_10.r T5_1.r suffix3099 = some suffix3100 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.l.v).add T4_10.r.v).add T5_1.r.v) T1_6.r T2_8.r T3_1.l T4_10.r T5_1.r ([893805634363847978] ++ tail) = some tail from by
      intro tail
      rfl) suffix3100
  | decide +kernel

theorem ok_root_1_10_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.l.v).add T5_1.l.v) T1_6.r T2_8.r T3_1.r T4_10.l T5_1.l suffix3100 = some suffix3241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.l.v).add T5_1.l.v) T1_6.r T2_8.r T3_1.r T4_10.l T5_1.l ([0, 925132059125116934, 1397368111199178758, 851187557692020266, 0, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 0, 2003765960211755014, 547, 547, 1364175622824693766, 547, 547, 0, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 0, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 3699086967549210878, 3986974295762653822, 3717989572820721670, 0, 547, 10366195188286754, 6484845710128642, 547, 547, 2909333270011918610, 547, 547, 797169608290790606, 262563375469434486, 2558051816135748394, 60986902294728710, 0, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 0, 547, 547, 547, 547, 547, 127, 547, 547, 3323955591244117250, 3562355919696778922, 3500752661690507926] ++ tail) = some tail from by
      intro tail
      rfl) suffix3241
  | decide +kernel

theorem ok_root_1_10_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.l.v).add T5_1.r.v) T1_6.r T2_8.r T3_1.r T4_10.l T5_1.r suffix3241 = some suffix3242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.l.v).add T5_1.r.v) T1_6.r T2_8.r T3_1.r T4_10.l T5_1.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3242
  | decide +kernel

theorem ok_root_1_10_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_1.l.v) T1_6.r T2_8.r T3_1.r T4_10.r T5_1.l suffix3242 = some suffix3360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_1.l.v) T1_6.r T2_8.r T3_1.r T4_10.r T5_1.l ([0, 1990845175856885846, 2245311635737923590, 2495001721034036166, 1675346177218840514, 0, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 0, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 0, 547, 547, 547, 547, 547, 547, 547, 547, 547, 17, 547, 547, 547, 2833507062212719478, 4202790835840627686, 4096089828508328118, 4355455826191570210, 4257955532026216958, 0, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 0, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 2490498395256559658, 2639170950825424114, 3553348367936247818, 3824655592741438498, 17, 4049413361384908178] ++ tail) = some tail from by
      intro tail
      rfl) suffix3360
  | decide +kernel

theorem ok_root_1_10_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_1.r.v) T1_6.r T2_8.r T3_1.r T4_10.r T5_1.r suffix3360 = some suffix3362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_1.r.v) T1_6.r T2_8.r T3_1.r T4_10.r T5_1.r ([0, 1966898308030410758] ++ tail) = some tail from by
      intro tail
      rfl) suffix3362
  | decide +kernel

theorem ok_root_1_10_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_8.v).add T3_1.v).add T4_10.v).add T5_1.v) T1_6 T2_8 T3_1 T4_10 T5_1 suffix2597 = some suffix3362 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_8 T3_1 T4_10 T5_1 suffix2598 = some suffix3362
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2606)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2602)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2600)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2599)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2599)
            · exact ok_root_1_10_1_b0
            · exact ok_root_1_10_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2600)
            · exact ok_root_1_10_1_b2
            · exact ok_root_1_10_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2601)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2601)
            · exact ok_root_1_10_1_b4
            · exact ok_root_1_10_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2602)
            · exact ok_root_1_10_1_b6
            · exact ok_root_1_10_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2604)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2603)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2603)
            · exact ok_root_1_10_1_b8
            · exact ok_root_1_10_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2604)
            · exact ok_root_1_10_1_b10
            · exact ok_root_1_10_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2605)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2605)
            · exact ok_root_1_10_1_b12
            · exact ok_root_1_10_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2606)
            · exact ok_root_1_10_1_b14
            · exact ok_root_1_10_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2848)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2739)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2691)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2691)
            · exact ok_root_1_10_1_b16
            · exact ok_root_1_10_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2738)
            · exact ok_root_1_10_1_b18
            · exact ok_root_1_10_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2810)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2810)
            · exact ok_root_1_10_1_b20
            · exact ok_root_1_10_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2847)
            · exact ok_root_1_10_1_b22
            · exact ok_root_1_10_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3100)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2986)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2985)
            · exact ok_root_1_10_1_b24
            · exact ok_root_1_10_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3099)
            · exact ok_root_1_10_1_b26
            · exact ok_root_1_10_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3242)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3241)
            · exact ok_root_1_10_1_b28
            · exact ok_root_1_10_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3360)
            · exact ok_root_1_10_1_b30
            · exact ok_root_1_10_1_b31

theorem ok_root_1_10_2 : run_root_1_10 T5_2 suffix3362 = some suffix3363 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_10 T5_2 ([1894497494314766630] ++ tail) = some tail from by
      intro tail
      rfl) suffix3363
  | decide +kernel

theorem ok_root_1_10_3 : run_root_1_10 T5_3 suffix3363 = some suffix3363 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_10 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3363
  | decide +kernel

theorem ok_root_1_10_4 : run_root_1_10 T5_4 suffix3363 = some suffix3363 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_10 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3363
  | decide +kernel

theorem ok_root_1_10_5 : run_root_1_10 T5_5 suffix3363 = some suffix3363 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_10 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3363
  | decide +kernel

theorem ok_root_1_10_6 : run_root_1_10 T5_6 suffix3363 = some suffix3363 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_10 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3363
  | decide +kernel

theorem ok_root_1_10_7 : run_root_1_10 T5_7 suffix3363 = some suffix3363 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_10 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3363
  | decide +kernel

theorem ok_root_1_10_8 : run_root_1_10 T5_8 suffix3363 = some suffix3363 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_10 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3363
  | decide +kernel

theorem ok_root_1_10_9 : run_root_1_10 T5_9 suffix3363 = some suffix3364 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_10 T5_9 ([3816880681967949954] ++ tail) = some tail from by
      intro tail
      rfl) suffix3364
  | decide +kernel

theorem ok_root_1_10_10 : run_root_1_10 T5_10 suffix3364 = some suffix3365 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_10 T5_10 ([3689367295124940938] ++ tail) = some tail from by
      intro tail
      rfl) suffix3365
  | decide +kernel

theorem ok_root_1_10_11 : run_root_1_10 T5_11 suffix3365 = some suffix3371 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_10 T5_11 ([0, 1792701739900597826, 2404928226376250794, 2027697361915508858, 2909330659102050242, 2990395713926359082] ++ tail) = some tail from by
      intro tail
      rfl) suffix3371
  | decide +kernel

theorem ok_root_1_10 : run_root_1 T4_10 suffix739 = some suffix3371 := by
  have h12 : allH [] run_root_1_10 suffix3371 = some suffix3371 := rfl
  have h11 := prepend (f := run_root_1_10) ok_root_1_10_11 h12
  have h10 := prepend (f := run_root_1_10) ok_root_1_10_10 h11
  have h9 := prepend (f := run_root_1_10) ok_root_1_10_9 h10
  have h8 := prepend (f := run_root_1_10) ok_root_1_10_8 h9
  have h7 := prepend (f := run_root_1_10) ok_root_1_10_7 h8
  have h6 := prepend (f := run_root_1_10) ok_root_1_10_6 h7
  have h5 := prepend (f := run_root_1_10) ok_root_1_10_5 h6
  have h4 := prepend (f := run_root_1_10) ok_root_1_10_4 h5
  have h3 := prepend (f := run_root_1_10) ok_root_1_10_3 h4
  have h2 := prepend (f := run_root_1_10) ok_root_1_10_2 h3
  have h1 := prepend (f := run_root_1_10) ok_root_1_10_1 h2
  have h0 := prepend (f := run_root_1_10) ok_root_1_10_0 h1
  exact h0

theorem ok_root_1_11 : run_root_1 T4_11 suffix3371 = some suffix3396 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_11 ([0, 2378390559187268486, 4040244396275267546, 0, 2958870841128487710, 0, 0, 5, 1909665143659165346, 3203455346324534806, 3653812130894753798, 0, 1712635958144268450, 2317025798390077514, 0, 3161534301887026970, 17, 2900326128276469746, 3019121735740020250, 0, 1219479620483553010, 2740873498057513394, 3271989472241130050, 3734174902217124426, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3396
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix49 = some suffix3396 := by
  have h12 : allH [] run_root_1 suffix3396 = some suffix3396 := rfl
  have h11 := prepend (f := run_root_1) ok_root_1_11 h12
  have h10 := prepend (f := run_root_1) ok_root_1_10 h11
  have h9 := prepend (f := run_root_1) ok_root_1_9 h10
  have h8 := prepend (f := run_root_1) ok_root_1_8 h9
  have h7 := prepend (f := run_root_1) ok_root_1_7 h8
  have h6 := prepend (f := run_root_1) ok_root_1_6 h7
  have h5 := prepend (f := run_root_1) ok_root_1_5 h6
  have h4 := prepend (f := run_root_1) ok_root_1_4 h5
  have h3 := prepend (f := run_root_1) ok_root_1_3 h4
  have h2 := prepend (f := run_root_1) ok_root_1_2 h3
  have h1 := prepend (f := run_root_1) ok_root_1_1 h2
  have h0 := prepend (f := run_root_1) ok_root_1_0 h1
  exact h0

theorem ok_root_2 : run_root T3_2 suffix3396 = some suffix3435 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 0, 3369368295049789446, 3545743136768671750, 3690166170647674886, 3670845347411886086, 3798023786559201286, 3572904717112795558, 3951796887439052806, 3416404398081840154, 3916330671131333150, 0, 4446270412120158214, 3474495229733814278, 0, 0, 0, 0, 4589176060046348774, 3906181348902273030, 3724484196523877698, 4418461657493798918, 3395721646958577826, 3895622008893453698, 3431750598261270410, 0, 3280998706066595846, 3663426695385333766, 3869739968650711078, 4175021570472117038, 3520049002210923618, 4131183601541264418, 0, 3967678413670483514, 0, 0, 3245021715834607506, 3941377469038736906, 3233591132816656266] ++ tail) = some tail from by
      intro tail
      rfl) suffix3435
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix3435 = some suffix3461 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([4176044946477072390, 4103076785801044406, 4571160755282649806, 3978457983238541886, 4077897831388549886, 3299144145146222090, 0, 0, 0, 0, 1894690140112543750, 2147256766172238342, 2957301891975327750, 0, 4418038281675621246, 0, 0, 2452863917833502726, 2722692815700844550, 2759513476392030486, 3110310298893570054, 0, 3406914529707237382, 4112638310379413510, 3798569818349638334, 4049606207861305350] ++ tail) = some tail from by
      intro tail
      rfl) suffix3461
  | decide +kernel

noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_8.v).add T3_4.v).add v.v) T1_6 T2_8 T3_4 v L5

theorem ok_root_4_0 : run_root_4 T4_0 suffix3461 = some suffix3461 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3461
  | decide +kernel

theorem ok_root_4_1 : run_root_4 T4_1 suffix3461 = some suffix3461 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3461
  | decide +kernel

theorem ok_root_4_2 : run_root_4 T4_2 suffix3461 = some suffix3461 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3461
  | decide +kernel

theorem ok_root_4_3 : run_root_4 T4_3 suffix3461 = some suffix3461 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3461
  | decide +kernel

theorem ok_root_4_4 : run_root_4 T4_4 suffix3461 = some suffix3461 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3461
  | decide +kernel

theorem ok_root_4_5 : run_root_4 T4_5 suffix3461 = some suffix3461 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3461
  | decide +kernel

theorem ok_root_4_6 : run_root_4 T4_6 suffix3461 = some suffix3461 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3461
  | decide +kernel

theorem ok_root_4_7 : run_root_4 T4_7 suffix3461 = some suffix3461 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3461
  | decide +kernel

theorem ok_root_4_8 : run_root_4 T4_8 suffix3461 = some suffix3462 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3462
  | decide +kernel

theorem ok_root_4_9 : run_root_4 T4_9 suffix3462 = some suffix3571 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_9 ([0, 7216918881580474, 1088071345603877458, 654319187321470974, 0, 0, 1042191886171617202, 1667378595620980578, 2864297401905022386, 0, 17, 17, 0, 0, 926799791181009790, 1291402322651508950, 447804696539831146, 1162676370468699254, 1069319037009541586, 1712405795742276106, 1327271891911579298, 1336384991797450322, 1669519341432870194, 925449529728179286, 1451411877581037126, 1308238077465991994, 1829784932591869046, 0, 2056327760087732230, 2522024293468187258, 2236638488713761678, 0, 2396378901175761362, 0, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 3400237441151805158, 490978722583301454, 0, 1103900875854544830, 2008613600311561990, 1567903578617462342, 2251808237644295766, 2017621219755913214, 17, 1298030227947593726, 2071997971734564862, 1568088270741872638, 0, 231, 231, 231, 231, 231, 231, 231, 231, 1514009916452061078, 775, 17, 775, 775, 775, 775, 1973138982276755454, 231, 231, 231, 1784032044981837822, 775, 775, 1820087230053552126, 2090083073358360574, 1819990095291518974, 2395949143783231486, 2054080733337882622, 2558052547983675350, 1954905051412152318, 0, 17, 2639116779243802446, 0, 775, 231, 231, 775, 775, 775, 775, 17, 231, 775, 775, 17, 17, 17, 0, 3368699481730886178] ++ tail) = some tail from by
      intro tail
      rfl) suffix3571
  | decide +kernel

theorem ok_root_4_10 : run_root_4 T4_10 suffix3571 = some suffix3719 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_10 ([0, 1713738404346958590, 2072456270515317074, 2191277460853626962, 2315976105582173502, 0, 0, 1542117832887531122, 2081890081061504482, 2397300384567977074, 3413825273171059182, 3306886772018258102, 3526943029201715390, 0, 1928226733087378298, 2440959713959660482, 2657299699066391162, 3080470131338438930, 3404747703746168618, 3314657724102363026, 0, 1390573907278303846, 1831676016620490758, 2236823966373638150, 1569227391514294386, 2144940475743451202, 1965596935163655954, 2460368371410859682, 5, 2011740355438842886, 2308934122053047030, 1695538977999690258, 2217165135359777474, 2028849416688900314, 2541582698208688354, 1901983427117194226, 0, 2398539784408571910, 2810483659928447066, 17, 2991032265235228250, 2578912476779254190, 3397784576335581190, 2876132803429273630, 0, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 4273922930730182018, 3207187455002851610, 3607391614098778450, 2405405983951240526, 2603837046372236146, 3545964485736928474, 3977302991803388962, 0, 1955309903393316110, 2513017256315039118, 2261677823247805394, 2729322108547345486, 2305851724488224638, 2675146310018731574, 13, 2828268851783601622, 1964493024432496294, 2585074893117579206, 2279859347440352574, 2810466066513174062, 2315175394121322494, 2729189505379168134, 2567262890005549046, 2891319272143417126, 2198064478619746198, 2423411585655094862, 2467980993543540694, 2648125107298635646, 0, 2837275793923296406, 2990398421629422554, 17, 17, 17, 0, 775, 775, 775, 775, 231, 231, 775, 775, 775, 775, 775, 775, 775, 231, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 17, 3107491943049309566, 3197563471879056590, 2945361853894504062, 3044441213015821878, 17, 2621103269557169894, 17, 2783233070739828310, 17, 17, 17, 0, 2873701179464207018, 2954369813022821702, 2945855530361371734, 3035434649038425758, 4607336322142717030, 3323665053118585578, 3080469968179350530, 3332671830578555666, 0, 3643419746119509986, 3967679765381678290, 17, 3341678780700518954, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3719
  | decide +kernel

theorem ok_root_4_11 : run_root_4 T4_11 suffix3719 = some suffix3722 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_11 ([0, 3697463941293140050, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3722
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix3461 = some suffix3722 := by
  have h12 : allH [] run_root_4 suffix3722 = some suffix3722 := rfl
  have h11 := prepend (f := run_root_4) ok_root_4_11 h12
  have h10 := prepend (f := run_root_4) ok_root_4_10 h11
  have h9 := prepend (f := run_root_4) ok_root_4_9 h10
  have h8 := prepend (f := run_root_4) ok_root_4_8 h9
  have h7 := prepend (f := run_root_4) ok_root_4_7 h8
  have h6 := prepend (f := run_root_4) ok_root_4_6 h7
  have h5 := prepend (f := run_root_4) ok_root_4_5 h6
  have h4 := prepend (f := run_root_4) ok_root_4_4 h5
  have h3 := prepend (f := run_root_4) ok_root_4_3 h4
  have h2 := prepend (f := run_root_4) ok_root_4_2 h3
  have h1 := prepend (f := run_root_4) ok_root_4_1 h2
  have h0 := prepend (f := run_root_4) ok_root_4_0 h1
  exact h0

theorem ok_root_5 : run_root T3_5 suffix3722 = some suffix3748 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3440758436669957450, 3170868386781602914, 3589375649186419502, 3779754317405020166, 4300945509962565042, 4607233720601796646, 4608645706987684302, 0, 0, 2684153088949718374, 17, 0, 0, 2945362227863153354, 3287636099834530250, 17, 3152527758917946574, 3197563381928135626, 3499305247633624066, 3350686091070876506, 3242599588688653138, 0, 0, 0, 3458772782678993490, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3748
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix3748 = some suffix3763 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([3332672216850171242, 2964151403807245626, 3404747704669782126, 2946493248050782334, 0, 0, 0, 3617791092745691142, 4321435694022623238, 3735475134855751730, 0, 0, 4609463450872545558, 3387181595280345210, 3125515729880246490] ++ tail) = some tail from by
      intro tail
      rfl) suffix3763
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix3763 = some suffix3803 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 2702274122623043106, 0, 3062755599803965446, 13, 2693161302429836450, 2945820347798323398, 0, 17, 2973184683718270982, 2973184991949398574, 2973707965143818246, 2756563609209078654, 2865054620033544854, 2919264762232012806, 2883723847417856006, 3206571419515438282, 3377734902469935902, 0, 0, 0, 2883820261489246214, 2892933022475214854, 2812140744664694790, 3463531995007369310, 3324474250838040582, 3833736019413987734, 3379233139503521798, 3834165413063915434, 3573105906265519682, 3136739556059605466, 0, 0, 3960468717391925254, 3997747982801551862, 9, 3217639835739278146, 0, 0, 4168523888309388322] ++ tail) = some tail from by
      intro tail
      rfl) suffix3803
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix3803 = some suffix3941 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 0, 2531084561969013486, 0, 3080470604775424222, 2422945075579184530, 2693161147174327370, 2747442061793435830, 0, 3027627722927009798, 3451317050876006406, 2794319503719604230, 1, 3026919714891198470, 3743544839006818310, 2758158653795647494, 3145669818681556998, 3413736700930516378, 4093779664344552474, 3607866603744116742, 3851631737221246982, 17, 3859591942836295258, 3625405798624747902, 4319363605804371974, 2431951403014567778, 0, 17, 0, 2774225060904874774, 3626142724240962302, 2703860182901530630, 3316621379980414982, 17, 17, 3341678433807230114, 4391015901151490694, 17, 4084770542559041026, 2999405355754292898, 0, 17, 17, 3868599176894736122, 17, 0, 17, 0, 3838238486662476478, 3715985675359613582, 3571361017850996714, 0, 0, 2955587584574971910, 2847685988839473158, 0, 1, 2668552613852872710, 1, 3118147831775543302, 3280540725416583174, 1, 3180995822122917894, 3442538078666391558, 2947415305743245318, 1, 2947169483210227718, 2884321196560687110, 0, 2783567617214259238, 0, 2614509246714503174, 2974919743534383110, 3306722606302101510, 3708012489975087110, 2974392742871810054, 3226822358759522310, 3616608612100907030, 4265934579119034374, 3424936246792110086, 3010395323146256390, 3386715362515821214, 3697463676599787614, 3464129588674060294, 3360937759259549702, 3170541884600567290, 0, 3508311611530053122, 4300944218075726914, 4012820637630963718, 4193798941028311046, 17, 4111792535618897594, 3868599290898727718, 4607680767670583614, 17, 17, 4138814915066635730, 17, 3958672378838380646, 4085317508047446022, 0, 4581864194406858758, 3793262913788047410, 3163754552128528390, 3878231320658960390, 4463072963401221202, 4581142886512574470, 3861425913360326662, 4571160755282649806, 4482676732511392022, 0, 3978141212037210118, 0, 4114409786542396190, 4062917295394068554, 4582025996479616674, 4077763249285850530, 3299794437038675946, 3600311250407025010, 3719970483573303186, 0, 5, 3493812551583766386, 3538688374827893646, 0, 0, 1318620243439398910, 2219235096774213166, 0, 899341672197251070, 0, 0, 9, 0, 7743865450131374, 7497903354420622, 268961288853277830] ++ tail) = some tail from by
      intro tail
      rfl) suffix3941
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_08
