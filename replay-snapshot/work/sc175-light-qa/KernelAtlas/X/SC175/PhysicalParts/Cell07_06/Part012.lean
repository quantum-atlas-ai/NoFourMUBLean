import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell07_06.Part011

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_6_10_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_7.r.r T2_6.r.r T3_9.l.r T4_6.l.l T5_10.r.l suffix13412 = some suffix13413 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_7.r.r T2_6.r.r T3_9.l.r T4_6.l.l T5_10.r.l ([2495080259528245246] ++ tail) = some tail from by
      intro tail
      rfl) suffix13413
  | decide +kernel

theorem ok_root_9_6_10_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_7.r.r T2_6.r.r T3_9.l.r T4_6.l.l T5_10.r.r suffix13413 = some suffix13414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_7.r.r T2_6.r.r T3_9.l.r T4_6.l.l T5_10.r.r ([2937154138972102518] ++ tail) = some tail from by
      intro tail
      rfl) suffix13414
  | decide +kernel

theorem ok_root_9_6_10_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_7.r.r T2_6.r.r T3_9.l.r T4_6.l.r T5_10.r.l suffix13414 = some suffix13414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_7.r.r T2_6.r.r T3_9.l.r T4_6.l.r T5_10.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13414
  | decide +kernel

theorem ok_root_9_6_10_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_7.r.r T2_6.r.r T3_9.l.r T4_6.l.r T5_10.r.r suffix13414 = some suffix13415 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_7.r.r T2_6.r.r T3_9.l.r T4_6.l.r T5_10.r.r ([1820854231126904830] ++ tail) = some tail from by
      intro tail
      rfl) suffix13415
  | decide +kernel

theorem ok_root_9_6_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.l.v).add T4_6.l.v).add T5_10.r.v) T1_7.r T2_6.r T3_9.l T4_6.l T5_10.r suffix13122 = some suffix13415 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.r T2_6.r T3_9.l T4_6.l T5_10.r suffix13123 = some suffix13415
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13322)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13277)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13191)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13176)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13143)
            · exact ok_root_9_6_10_b25_b0
            · exact ok_root_9_6_10_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13177)
            · exact ok_root_9_6_10_b25_b2
            · exact ok_root_9_6_10_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13251)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13218)
            · exact ok_root_9_6_10_b25_b4
            · exact ok_root_9_6_10_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13252)
            · exact ok_root_9_6_10_b25_b6
            · exact ok_root_9_6_10_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13295)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13294)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13278)
            · exact ok_root_9_6_10_b25_b8
            · exact ok_root_9_6_10_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13294)
            · exact ok_root_9_6_10_b25_b10
            · exact ok_root_9_6_10_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13321)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13296)
            · exact ok_root_9_6_10_b25_b12
            · exact ok_root_9_6_10_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13321)
            · exact ok_root_9_6_10_b25_b14
            · exact ok_root_9_6_10_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13409)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13357)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13323)
            · exact ok_root_9_6_10_b25_b16
            · exact ok_root_9_6_10_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13351)
            · exact ok_root_9_6_10_b25_b18
            · exact ok_root_9_6_10_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13391)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13358)
            · exact ok_root_9_6_10_b25_b20
            · exact ok_root_9_6_10_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13392)
            · exact ok_root_9_6_10_b25_b22
            · exact ok_root_9_6_10_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13412)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13411)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13410)
            · exact ok_root_9_6_10_b25_b24
            · exact ok_root_9_6_10_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13411)
            · exact ok_root_9_6_10_b25_b26
            · exact ok_root_9_6_10_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13413)
            · exact ok_root_9_6_10_b25_b28
            · exact ok_root_9_6_10_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13414)
            · exact ok_root_9_6_10_b25_b30
            · exact ok_root_9_6_10_b25_b31

theorem ok_root_9_6_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.l.v).add T4_6.r.v).add T5_10.l.v) T1_7.r T2_6.r T3_9.l T4_6.r T5_10.l suffix13415 = some suffix13415 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.l.v).add T4_6.r.v).add T5_10.l.v) T1_7.r T2_6.r T3_9.l T4_6.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13415
  | decide +kernel

theorem ok_root_9_6_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.l.v).add T4_6.r.v).add T5_10.r.v) T1_7.r T2_6.r T3_9.l T4_6.r T5_10.r suffix13415 = some suffix13418 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.l.v).add T4_6.r.v).add T5_10.r.v) T1_7.r T2_6.r T3_9.l T4_6.r T5_10.r ([0, 7564938486103686, 295752089348149246] ++ tail) = some tail from by
      intro tail
      rfl) suffix13418
  | decide +kernel

theorem ok_root_9_6_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.r.v).add T4_6.l.v).add T5_10.l.v) T1_7.r T2_6.r T3_9.r T4_6.l T5_10.l suffix13418 = some suffix13419 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.r.v).add T4_6.l.v).add T5_10.l.v) T1_7.r T2_6.r T3_9.r T4_6.l T5_10.l ([312686558476574718] ++ tail) = some tail from by
      intro tail
      rfl) suffix13419
  | decide +kernel

theorem ok_root_9_6_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.r.v).add T4_6.l.v).add T5_10.r.v) T1_7.r T2_6.r T3_9.r T4_6.l T5_10.r suffix13419 = some suffix13577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.r.v).add T4_6.l.v).add T5_10.r.v) T1_7.r T2_6.r T3_9.r T4_6.l T5_10.r ([0, 0, 691, 691, 691, 691, 691, 691, 691, 1171, 691, 691, 691, 691, 691, 691, 0, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 283, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 6422525301321638, 0, 1171, 691, 1171, 1171, 691, 1171, 691, 691, 1171, 691, 1171, 1171, 691, 691, 1171, 691, 691, 1171, 691, 691, 1171, 924761927581147134, 0, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 8414754637659762, 1747904161158971390, 2054803587611680766, 807983050882478078, 2055076434224955390, 555966344514686974, 2099903169822727910, 0, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 798845897941503998, 0, 1171, 691, 1171, 1171, 1171, 691, 1171, 1171, 691, 1171, 691, 691, 1171, 1171, 1171, 1171, 1171, 691, 1171, 691, 691, 1171, 5, 1345211075884227698, 556900631580483582, 2802543275393686982, 1640868799228956670, 5, 1523977733989277694] ++ tail) = some tail from by
      intro tail
      rfl) suffix13577
  | decide +kernel

theorem ok_root_9_6_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.r.v).add T4_6.r.v).add T5_10.l.v) T1_7.r T2_6.r T3_9.r T4_6.r T5_10.l suffix13577 = some suffix13577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.r.v).add T4_6.r.v).add T5_10.l.v) T1_7.r T2_6.r T3_9.r T4_6.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13577
  | decide +kernel

theorem ok_root_9_6_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.r.v).add T4_6.r.v).add T5_10.r.v) T1_7.r T2_6.r T3_9.r T4_6.r T5_10.r suffix13577 = some suffix13581 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.r.v).add T4_6.r.v).add T5_10.r.v) T1_7.r T2_6.r T3_9.r T4_6.r T5_10.r ([0, 7521439249997126, 7583573962510142, 7592679586524662] ++ tail) = some tail from by
      intro tail
      rfl) suffix13581
  | decide +kernel

theorem ok_root_9_6_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_6.v).add T3_9.v).add T4_6.v).add T5_10.v) T1_7 T2_6 T3_9 T4_6 T5_10 suffix11961 = some suffix13581 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_6 T3_9 T4_6 T5_10 suffix11962 = some suffix13581
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12490)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12326)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12246)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12245)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11974)
            · exact ok_root_9_6_10_b0
            · exact ok_root_9_6_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12245)
            · exact ok_root_9_6_10_b2
            · exact ok_root_9_6_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12248)
            · exact ok_root_9_6_10_b4
            · exact ok_root_9_6_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12325)
            · exact ok_root_9_6_10_b6
            · exact ok_root_9_6_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12453)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12453)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12327)
            · exact ok_root_9_6_10_b8
            · exact ok_root_9_6_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12453)
            · exact ok_root_9_6_10_b10
            · exact ok_root_9_6_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12490)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12453)
            · exact ok_root_9_6_10_b12
            · exact ok_root_9_6_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12490)
            · exact ok_root_9_6_10_b14
            · exact ok_root_9_6_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13117)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12939)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12937)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12528)
            · exact ok_root_9_6_10_b16
            · exact ok_root_9_6_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12938)
            · exact ok_root_9_6_10_b18
            · exact ok_root_9_6_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13116)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12944)
            · exact ok_root_9_6_10_b20
            · exact ok_root_9_6_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13116)
            · exact ok_root_9_6_10_b22
            · exact ok_root_9_6_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13418)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13415)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13122)
            · exact ok_root_9_6_10_b24
            · exact ok_root_9_6_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13415)
            · exact ok_root_9_6_10_b26
            · exact ok_root_9_6_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13577)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13419)
            · exact ok_root_9_6_10_b28
            · exact ok_root_9_6_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13577)
            · exact ok_root_9_6_10_b30
            · exact ok_root_9_6_10_b31

theorem ok_root_9_6_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.l.v).add T5_11.l.v) T1_7.l T2_6.l T3_9.l T4_6.l T5_11.l suffix13582 = some suffix13663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.l.v).add T5_11.l.v) T1_7.l T2_6.l T3_9.l T4_6.l T5_11.l ([0, 1274515203794236682, 945752560176534666, 1328188062198208210, 2004097562058667170, 909538015066371650, 1751896112051721250, 1769911948011705698, 1080860732645136306, 1472674476087055570, 684544068901623626, 0, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 2418429568855790826, 891708384904984962, 0, 283, 283, 283, 17, 1008802877532984482, 17, 711266037638624826, 17, 283, 283, 283, 283, 283, 1283522222958179434, 283, 927491347261158906, 283, 283, 283, 283, 691, 17, 909723788604495242, 17, 283, 283, 283, 283, 283, 283, 283, 283, 2202256890165064802, 459363018627537170, 1481680460176758474] ++ tail) = some tail from by
      intro tail
      rfl) suffix13663
  | decide +kernel

theorem ok_root_9_6_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.l.v).add T5_11.r.v) T1_7.l T2_6.l T3_9.l T4_6.l T5_11.r suffix13663 = some suffix13664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.l.v).add T5_11.r.v) T1_7.l T2_6.l T3_9.l T4_6.l T5_11.r ([2958860991731922170] ++ tail) = some tail from by
      intro tail
      rfl) suffix13664
  | decide +kernel

theorem ok_root_9_6_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.r.v).add T5_11.l.v) T1_7.l T2_6.l T3_9.l T4_6.r T5_11.l suffix13664 = some suffix13665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.r.v).add T5_11.l.v) T1_7.l T2_6.l T3_9.l T4_6.r T5_11.l ([774614820328905870] ++ tail) = some tail from by
      intro tail
      rfl) suffix13665
  | decide +kernel

theorem ok_root_9_6_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.r.v).add T5_11.r.v) T1_7.l T2_6.l T3_9.l T4_6.r T5_11.r suffix13665 = some suffix13665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.r.v).add T5_11.r.v) T1_7.l T2_6.l T3_9.l T4_6.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13665
  | decide +kernel

theorem ok_root_9_6_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.r.v).add T4_6.l.v).add T5_11.l.v) T1_7.l T2_6.l T3_9.r T4_6.l T5_11.l suffix13665 = some suffix13705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.r.v).add T4_6.l.v).add T5_11.l.v) T1_7.l T2_6.l T3_9.r T4_6.l T5_11.l ([0, 522413199710991754, 1229480199674041402, 0, 691, 17, 17, 17, 691, 691, 512755510160652146, 17, 691, 691, 17, 17, 691, 691, 17, 17, 691, 17, 691, 691, 691, 691, 691, 691, 691, 691, 2022113004185736142, 90068047120677010, 17, 0, 691, 691, 691, 691, 17, 8854021221267442] ++ tail) = some tail from by
      intro tail
      rfl) suffix13705
  | decide +kernel

theorem ok_root_9_6_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.r.v).add T4_6.l.v).add T5_11.r.v) T1_7.l T2_6.l T3_9.r T4_6.l T5_11.r suffix13705 = some suffix13706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.r.v).add T4_6.l.v).add T5_11.r.v) T1_7.l T2_6.l T3_9.r T4_6.l T5_11.r ([2517508486882665302] ++ tail) = some tail from by
      intro tail
      rfl) suffix13706
  | decide +kernel

theorem ok_root_9_6_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.r.v).add T4_6.r.v).add T5_11.l.v) T1_7.l T2_6.l T3_9.r T4_6.r T5_11.l suffix13706 = some suffix13707 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.r.v).add T4_6.r.v).add T5_11.l.v) T1_7.l T2_6.l T3_9.r T4_6.r T5_11.l ([8678279639751362] ++ tail) = some tail from by
      intro tail
      rfl) suffix13707
  | decide +kernel

theorem ok_root_9_6_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.r.v).add T4_6.r.v).add T5_11.r.v) T1_7.l T2_6.l T3_9.r T4_6.r T5_11.r suffix13707 = some suffix13707 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_9.r.v).add T4_6.r.v).add T5_11.r.v) T1_7.l T2_6.l T3_9.r T4_6.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13707
  | decide +kernel

theorem ok_root_9_6_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.l.v).add T4_6.l.v).add T5_11.l.v) T1_7.l T2_6.r T3_9.l T4_6.l T5_11.l suffix13707 = some suffix13841 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.l.v).add T4_6.l.v).add T5_11.l.v) T1_7.l T2_6.r T3_9.l T4_6.l T5_11.l ([0, 1732584041526565010, 13, 1462491209346062418, 1958322574583944802, 13, 13, 0, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 2526224727504221842, 1453536786020342386, 13, 0, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 0, 283, 283, 1535723578836464698, 17, 1152723864728368570, 283, 13, 1391352806274667898, 13, 13, 283, 2328357924402041678, 283, 691, 17, 283, 17, 283, 2256299853866144742, 283, 13, 283, 2202256684195566526, 283, 13, 1079856764397378138, 1670312100246157378, 0, 283, 283, 283, 283, 283, 283, 283, 13, 13, 0, 283, 283, 283, 13, 283, 13, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 691, 283, 2827284206174906690, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix13841
  | decide +kernel

theorem ok_root_9_6_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.l.v).add T4_6.l.v).add T5_11.r.v) T1_7.l T2_6.r T3_9.l T4_6.l T5_11.r suffix13841 = some suffix13844 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.l.v).add T4_6.l.v).add T5_11.r.v) T1_7.l T2_6.r T3_9.l T4_6.l T5_11.r ([0, 2751695340627358762, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix13844
  | decide +kernel

theorem ok_root_9_6_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.l.v).add T4_6.r.v).add T5_11.l.v) T1_7.l T2_6.r T3_9.l T4_6.r T5_11.l suffix13844 = some suffix13845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.l.v).add T4_6.r.v).add T5_11.l.v) T1_7.l T2_6.r T3_9.l T4_6.r T5_11.l ([2002949552413928210] ++ tail) = some tail from by
      intro tail
      rfl) suffix13845
  | decide +kernel

theorem ok_root_9_6_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.l.v).add T4_6.r.v).add T5_11.r.v) T1_7.l T2_6.r T3_9.l T4_6.r T5_11.r suffix13845 = some suffix13845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.l.v).add T4_6.r.v).add T5_11.r.v) T1_7.l T2_6.r T3_9.l T4_6.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13845
  | decide +kernel

theorem ok_root_9_6_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.r.v).add T4_6.l.v).add T5_11.l.v) T1_7.l T2_6.r T3_9.r T4_6.l T5_11.l suffix13845 = some suffix13942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.r.v).add T4_6.l.v).add T5_11.l.v) T1_7.l T2_6.r T3_9.r T4_6.l T5_11.l ([0, 1210417173738330106, 1778292938882979298, 1052940720529495922, 1642160205845129538, 13, 0, 691, 691, 691, 746995209694345002, 691, 691, 691, 17, 691, 691, 691, 764552014209079418, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 283, 691, 691, 691, 691, 691, 0, 17, 17, 17, 1292308798928524618, 17, 13, 691, 17, 691, 17, 691, 691, 691, 691, 2157220722373849990, 691, 17, 691, 691, 691, 17, 683689530996693554, 1382196073530251234, 864687756269438790, 2049133688027645090, 323577482894014946, 1143646031002859362, 0, 691, 691, 13, 13, 691, 691, 13, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 2242427583769196622, 1308937813691902698, 13, 1107089977307486582, 2309471404625921850, 1088375781319396042, 1615732343923706058] ++ tail) = some tail from by
      intro tail
      rfl) suffix13942
  | decide +kernel

theorem ok_root_9_6_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.r.v).add T4_6.l.v).add T5_11.r.v) T1_7.l T2_6.r T3_9.r T4_6.l T5_11.r suffix13942 = some suffix13947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.r.v).add T4_6.l.v).add T5_11.r.v) T1_7.l T2_6.r T3_9.r T4_6.l T5_11.r ([0, 2625594654425301918, 17, 2697124019603989946, 2679223970504992026] ++ tail) = some tail from by
      intro tail
      rfl) suffix13947
  | decide +kernel

theorem ok_root_9_6_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.r.v).add T4_6.r.v).add T5_11.l.v) T1_7.l T2_6.r T3_9.r T4_6.r T5_11.l suffix13947 = some suffix13948 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.r.v).add T4_6.r.v).add T5_11.l.v) T1_7.l T2_6.r T3_9.r T4_6.r T5_11.l ([1381756269373205234] ++ tail) = some tail from by
      intro tail
      rfl) suffix13948
  | decide +kernel

theorem ok_root_9_6_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.r.v).add T4_6.r.v).add T5_11.r.v) T1_7.l T2_6.r T3_9.r T4_6.r T5_11.r suffix13948 = some suffix13949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.r.v).add T3_9.r.v).add T4_6.r.v).add T5_11.r.v) T1_7.l T2_6.r T3_9.r T4_6.r T5_11.r ([2210304251415480674] ++ tail) = some tail from by
      intro tail
      rfl) suffix13949
  | decide +kernel

theorem ok_root_9_6_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.l.v).add T4_6.l.v).add T5_11.l.v) T1_7.r T2_6.l T3_9.l T4_6.l T5_11.l suffix13949 = some suffix14077 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.l.v).add T4_6.l.v).add T5_11.l.v) T1_7.r T2_6.l T3_9.l T4_6.l T5_11.l ([0, 2309887287865443938, 1697476439524268050, 2076060893084951930, 2580419959216219178, 1229462769631410082, 0, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 2841592960526091706, 1481584264804071922, 2193126858167465898, 0, 283, 283, 283, 283, 691, 691, 1171, 1823955255486026786, 283, 283, 283, 283, 283, 283, 283, 283, 283, 2886735394679087846, 283, 2310344504414913534, 691, 691, 1171, 2256301334756901838, 283, 283, 283, 283, 283, 691, 283, 283, 2733682560250332394, 1414127002023566310, 1932041268266833698, 9, 2552871222935152298, 1913429954967062554, 0, 1171, 1171, 283, 283, 283, 283, 283, 283, 283, 3800026101016425730, 1171, 9, 2138433576388413890, 0, 1171, 3183665510556205902, 1171, 9, 691, 3246786372867703526, 1171, 2661485053156344774, 283, 3435805624411612062, 283, 283, 691, 691, 691, 691, 1171, 1171, 1171, 3485231188930831174, 1171, 9, 1171, 3701245744449111022, 1171, 9, 691, 691, 1171, 3147548829916169330, 3057432375867426362, 1859483207224035770, 2372928688986884042] ++ tail) = some tail from by
      intro tail
      rfl) suffix14077
  | decide +kernel

theorem ok_root_9_6_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.l.v).add T4_6.l.v).add T5_11.r.v) T1_7.r T2_6.l T3_9.l T4_6.l T5_11.r suffix14077 = some suffix14078 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.l.v).add T4_6.l.v).add T5_11.r.v) T1_7.r T2_6.l T3_9.l T4_6.l T5_11.r ([2931110893702023266] ++ tail) = some tail from by
      intro tail
      rfl) suffix14078
  | decide +kernel

theorem ok_root_9_6_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.l.v).add T4_6.r.v).add T5_11.l.v) T1_7.r T2_6.l T3_9.l T4_6.r T5_11.l suffix14078 = some suffix14079 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.l.v).add T4_6.r.v).add T5_11.l.v) T1_7.r T2_6.l T3_9.l T4_6.r T5_11.l ([1724181111651126358] ++ tail) = some tail from by
      intro tail
      rfl) suffix14079
  | decide +kernel

theorem ok_root_9_6_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.l.v).add T4_6.r.v).add T5_11.r.v) T1_7.r T2_6.l T3_9.l T4_6.r T5_11.r suffix14079 = some suffix14079 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.l.v).add T4_6.r.v).add T5_11.r.v) T1_7.r T2_6.l T3_9.l T4_6.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14079
  | decide +kernel

theorem ok_root_9_6_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.r.v).add T4_6.l.v).add T5_11.l.v) T1_7.r T2_6.l T3_9.r T4_6.l T5_11.l suffix14079 = some suffix14206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.r.v).add T4_6.l.v).add T5_11.l.v) T1_7.r T2_6.l T3_9.r T4_6.l T5_11.l ([0, 1850977789359310010, 891710493246469922, 17, 0, 691, 691, 691, 17, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 17, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 2589567467066213450, 0, 1171, 17, 17, 1171, 17, 1171, 17, 691, 17, 17, 1171, 17, 1171, 1171, 691, 1454659828435989922, 1171, 17, 691, 691, 1171, 17, 1679839775410824866, 0, 691, 17, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 17, 0, 17, 17, 691, 691, 17, 2472132172846826962, 1580471634775926698, 2409425152234439866, 0, 691, 691, 1171, 2661581904668803926, 691, 691, 691, 17, 691, 691, 691, 691, 691, 691, 691, 691, 3728355715460092742, 3602377719009157846, 1171, 2985551184726393774, 691, 2985577946667189206, 3057679280652329790, 691, 691, 691, 691, 691, 691, 691, 691, 3138840440125900098, 1454660468283366314, 2202117470257669954, 1693352035564804050, 3166029327176283234, 1211466616594557186, 2040128741704771234] ++ tail) = some tail from by
      intro tail
      rfl) suffix14206
  | decide +kernel

theorem ok_root_9_6_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.r.v).add T4_6.l.v).add T5_11.r.v) T1_7.r T2_6.l T3_9.r T4_6.l T5_11.r suffix14206 = some suffix14207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.r.v).add T4_6.l.v).add T5_11.r.v) T1_7.r T2_6.l T3_9.r T4_6.l T5_11.r ([2886804964869178994] ++ tail) = some tail from by
      intro tail
      rfl) suffix14207
  | decide +kernel

theorem ok_root_9_6_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.r.v).add T4_6.r.v).add T5_11.l.v) T1_7.r T2_6.l T3_9.r T4_6.r T5_11.l suffix14207 = some suffix14208 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.r.v).add T4_6.r.v).add T5_11.l.v) T1_7.r T2_6.l T3_9.r T4_6.r T5_11.l ([414328632105110734] ++ tail) = some tail from by
      intro tail
      rfl) suffix14208
  | decide +kernel

theorem ok_root_9_6_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.r.v).add T4_6.r.v).add T5_11.r.v) T1_7.r T2_6.l T3_9.r T4_6.r T5_11.r suffix14208 = some suffix14208 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.l.v).add T3_9.r.v).add T4_6.r.v).add T5_11.r.v) T1_7.r T2_6.l T3_9.r T4_6.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14208
  | decide +kernel

theorem ok_root_9_6_11_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.l T3_9.l.l T4_6.l.l T5_11.l.l suffix14209 = some suffix14242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.l T3_9.l.l T4_6.l.l T5_11.l.l ([0, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283] ++ tail) = some tail from by
      intro tail
      rfl) suffix14242
  | decide +kernel

theorem ok_root_9_6_11_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.l T3_9.l.l T4_6.l.l T5_11.l.r suffix14242 = some suffix14243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.l T3_9.l.l T4_6.l.l T5_11.l.r ([4435315724749281782] ++ tail) = some tail from by
      intro tail
      rfl) suffix14243
  | decide +kernel

theorem ok_root_9_6_11_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.l T3_9.l.l T4_6.l.r T5_11.l.l suffix14243 = some suffix14244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.l T3_9.l.l T4_6.l.r T5_11.l.l ([1553095363889675382] ++ tail) = some tail from by
      intro tail
      rfl) suffix14244
  | decide +kernel

theorem ok_root_9_6_11_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.l T3_9.l.l T4_6.l.r T5_11.l.r suffix14244 = some suffix14245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.l T3_9.l.l T4_6.l.r T5_11.l.r ([2247292035439720770] ++ tail) = some tail from by
      intro tail
      rfl) suffix14245
  | decide +kernel

theorem ok_root_9_6_11_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.l T3_9.l.r T4_6.l.l T5_11.l.l suffix14245 = some suffix14278 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.l T3_9.l.r T4_6.l.l T5_11.l.l ([0, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283] ++ tail) = some tail from by
      intro tail
      rfl) suffix14278
  | decide +kernel

theorem ok_root_9_6_11_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.l T3_9.l.r T4_6.l.l T5_11.l.r suffix14278 = some suffix14311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.l T3_9.l.r T4_6.l.l T5_11.l.r ([0, 283, 2751696847359427318, 283, 2274314840324592650, 283, 2724675275457249990, 283, 17, 283, 2769710876703064958, 283, 283, 283, 2742689313390805838, 283, 2130199218784302218, 283, 3220071826703221406, 283, 2679639364772529086, 691, 3229079068991447654, 283, 2643610593607213966, 283, 3364186800147989254, 283, 283, 283, 691, 283, 2661624665875325986] ++ tail) = some tail from by
      intro tail
      rfl) suffix14311
  | decide +kernel

theorem ok_root_9_6_11_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.l T3_9.l.r T4_6.l.r T5_11.l.l suffix14311 = some suffix14312 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.l T3_9.l.r T4_6.l.r T5_11.l.l ([1674736667310862334] ++ tail) = some tail from by
      intro tail
      rfl) suffix14312
  | decide +kernel

theorem ok_root_9_6_11_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.l T3_9.l.r T4_6.l.r T5_11.l.r suffix14312 = some suffix14313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.l T3_9.l.r T4_6.l.r T5_11.l.r ([1977076229965134026] ++ tail) = some tail from by
      intro tail
      rfl) suffix14313
  | decide +kernel

theorem ok_root_9_6_11_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.r T3_9.l.l T4_6.l.l T5_11.l.l suffix14313 = some suffix14337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.r T3_9.l.l T4_6.l.l T5_11.l.l ([0, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283] ++ tail) = some tail from by
      intro tail
      rfl) suffix14337
  | decide +kernel

theorem ok_root_9_6_11_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.r T3_9.l.l T4_6.l.l T5_11.l.r suffix14337 = some suffix14338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.r T3_9.l.l T4_6.l.l T5_11.l.r ([3336380079329642818] ++ tail) = some tail from by
      intro tail
      rfl) suffix14338
  | decide +kernel

theorem ok_root_9_6_11_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.r T3_9.l.l T4_6.l.r T5_11.l.l suffix14338 = some suffix14339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.r T3_9.l.l T4_6.l.r T5_11.l.l ([1984275447062105222] ++ tail) = some tail from by
      intro tail
      rfl) suffix14339
  | decide +kernel

theorem ok_root_9_6_11_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.r T3_9.l.l T4_6.l.r T5_11.l.r suffix14339 = some suffix14340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.r T3_9.l.l T4_6.l.r T5_11.l.r ([2390377867137272386] ++ tail) = some tail from by
      intro tail
      rfl) suffix14340
  | decide +kernel

theorem ok_root_9_6_11_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.r T3_9.l.r T4_6.l.l T5_11.l.l suffix14340 = some suffix14373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.r T3_9.l.r T4_6.l.l T5_11.l.l ([0, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283] ++ tail) = some tail from by
      intro tail
      rfl) suffix14373
  | decide +kernel

theorem ok_root_9_6_11_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.r T3_9.l.r T4_6.l.l T5_11.l.r suffix14373 = some suffix14404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.r T3_9.l.r T4_6.l.l T5_11.l.r ([0, 283, 2796731912103445554, 283, 283, 283, 2778717565234152454, 283, 13, 283, 13, 283, 691, 13, 283, 13, 283, 3611884453403394982, 283, 283, 283, 691, 283, 2688645748495123706, 283, 4080258196459463850, 283, 691, 4215366314255115378, 283, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix14404
  | decide +kernel

theorem ok_root_9_6_11_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.r T3_9.l.r T4_6.l.r T5_11.l.l suffix14404 = some suffix14405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.r T3_9.l.r T4_6.l.r T5_11.l.l ([2119462797856030718] ++ tail) = some tail from by
      intro tail
      rfl) suffix14405
  | decide +kernel

theorem ok_root_9_6_11_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.r T3_9.l.r T4_6.l.r T5_11.l.r suffix14405 = some suffix14406 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.r T3_9.l.r T4_6.l.r T5_11.l.r ([2201349828266084906] ++ tail) = some tail from by
      intro tail
      rfl) suffix14406
  | decide +kernel

theorem ok_root_9_6_11_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.l T3_9.l.l T4_6.l.l T5_11.l.l suffix14406 = some suffix14431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.l T3_9.l.l T4_6.l.l T5_11.l.l ([0, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 4294775856611464898, 4141495019724871394, 4061278825509106890, 283, 9, 283, 4267683581310015130, 283, 283] ++ tail) = some tail from by
      intro tail
      rfl) suffix14431
  | decide +kernel

theorem ok_root_9_6_11_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.l T3_9.l.l T4_6.l.l T5_11.l.r suffix14431 = some suffix14432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.l T3_9.l.l T4_6.l.l T5_11.l.r ([3426595097110120458] ++ tail) = some tail from by
      intro tail
      rfl) suffix14432
  | decide +kernel

theorem ok_root_9_6_11_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.l T3_9.l.l T4_6.l.r T5_11.l.l suffix14432 = some suffix14433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.l T3_9.l.l T4_6.l.r T5_11.l.l ([2210472770786274598] ++ tail) = some tail from by
      intro tail
      rfl) suffix14433
  | decide +kernel

theorem ok_root_9_6_11_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.l T3_9.l.l T4_6.l.r T5_11.l.r suffix14433 = some suffix14434 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.l T3_9.l.l T4_6.l.r T5_11.l.r ([2652098419310799242] ++ tail) = some tail from by
      intro tail
      rfl) suffix14434
  | decide +kernel

theorem ok_root_9_6_11_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.l T3_9.l.r T4_6.l.l T5_11.l.l suffix14434 = some suffix14467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.l T3_9.l.r T4_6.l.l T5_11.l.l ([0, 283, 283, 283, 283, 283, 691, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 4006263782832609018, 4268444640296047746, 1171, 3390549725812114810, 691, 691, 691, 691, 691, 4132434769386411714, 283, 283, 691, 691, 691, 691] ++ tail) = some tail from by
      intro tail
      rfl) suffix14467
  | decide +kernel

theorem ok_root_9_6_11_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.l T3_9.l.r T4_6.l.l T5_11.l.r suffix14467 = some suffix14468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.l T3_9.l.r T4_6.l.l T5_11.l.r ([4250823295719418458] ++ tail) = some tail from by
      intro tail
      rfl) suffix14468
  | decide +kernel

theorem ok_root_9_6_11_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.l T3_9.l.r T4_6.l.r T5_11.l.l suffix14468 = some suffix14497 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.l T3_9.l.r T4_6.l.r T5_11.l.l ([0, 283, 283, 283, 283, 283, 283, 1171, 1171, 283, 283, 283, 283, 283, 283, 283, 283, 1171, 2571192866225440394, 1171, 1171, 1171, 1171, 283, 283, 1171, 2778305672525605074, 1171, 1328558608927996514] ++ tail) = some tail from by
      intro tail
      rfl) suffix14497
  | decide +kernel

theorem ok_root_9_6_11_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.l T3_9.l.r T4_6.l.r T5_11.l.r suffix14497 = some suffix14498 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.l T3_9.l.r T4_6.l.r T5_11.l.r ([2535303947701348706] ++ tail) = some tail from by
      intro tail
      rfl) suffix14498
  | decide +kernel

theorem ok_root_9_6_11_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.r T3_9.l.l T4_6.l.l T5_11.l.l suffix14498 = some suffix14499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.r T3_9.l.l T4_6.l.l T5_11.l.l ([3969625655225622350] ++ tail) = some tail from by
      intro tail
      rfl) suffix14499
  | decide +kernel

theorem ok_root_9_6_11_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.r T3_9.l.l T4_6.l.l T5_11.l.r suffix14499 = some suffix14500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.r T3_9.l.l T4_6.l.l T5_11.l.r ([4611216724535499554] ++ tail) = some tail from by
      intro tail
      rfl) suffix14500
  | decide +kernel

theorem ok_root_9_6_11_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.r T3_9.l.l T4_6.l.r T5_11.l.l suffix14500 = some suffix14501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.r T3_9.l.l T4_6.l.r T5_11.l.l ([2479592626951393278] ++ tail) = some tail from by
      intro tail
      rfl) suffix14501
  | decide +kernel

theorem ok_root_9_6_11_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.r T3_9.l.l T4_6.l.r T5_11.l.r suffix14501 = some suffix14502 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.r T3_9.l.l T4_6.l.r T5_11.l.r ([3120814226179017998] ++ tail) = some tail from by
      intro tail
      rfl) suffix14502
  | decide +kernel

theorem ok_root_9_6_11_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.r T3_9.l.r T4_6.l.l T5_11.l.l suffix14502 = some suffix14531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.r T3_9.l.r T4_6.l.l T5_11.l.l ([0, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 691, 691, 283, 283, 3563436988130400890, 3861470772459477146, 283, 283, 691, 691, 691, 691, 691, 691, 691, 691] ++ tail) = some tail from by
      intro tail
      rfl) suffix14531
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_06
