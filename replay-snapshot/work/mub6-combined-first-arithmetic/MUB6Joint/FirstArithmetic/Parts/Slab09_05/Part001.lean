import MUB6Joint.FirstArithmetic.Parts.Slab09_05.Part000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab09_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_0_8_8_b27_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_5.r.r T3_0.l.r T4_8.r.r T5_8.r.l suffix1357 = some suffix1390 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_5.r.r T3_0.l.r T4_8.r.r T5_8.r.l ([0, 800455447250288958, 2367, 359212892628632078, 2367, 962826505261015046, 2367, 404653010814894086, 2391, 674196121851241062, 2367, 214917152717767518, 2383, 665588612253737046, 2407, 89330333298598134, 2407, 1398898091215536134, 2367, 2387, 2387, 1669280764600500230, 2407, 2411, 2387, 1272568405729378574, 2399, 2411, 2387, 1480023795441573894, 2399, 2407, 2407] ++ tail) = some tail from by
      intro tail
      rfl) suffix1390
  | decide +kernel

theorem ok_root_0_8_8_b27_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_5.r.r T3_0.l.r T4_8.r.r T5_8.r.r suffix1390 = some suffix1423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_5.r.r T3_0.l.r T4_8.r.r T5_8.r.r ([0, 2367, 2367, 2367, 2367, 2367, 2367, 2367, 2367, 2367, 2367, 2367, 2367, 2367, 2367, 2367, 2367, 2367, 2367, 2367, 2367, 2367, 2367, 2367, 2367, 2367, 2367, 2367, 2367, 2367, 2367, 2367, 2367] ++ tail) = some tail from by
      intro tail
      rfl) suffix1423
  | decide +kernel

theorem ok_root_0_8_8_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_9.r T2_5.r T3_0.l T4_8.r T5_8.r suffix429 = some suffix1423 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_9.r T2_5.r T3_0.l T4_8.r T5_8.r suffix430 = some suffix1423
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix907)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix669)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix562)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix496)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix463)
            · exact ok_root_0_8_8_b27_b0
            · exact ok_root_0_8_8_b27_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix529)
            · exact ok_root_0_8_8_b27_b2
            · exact ok_root_0_8_8_b27_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix611)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix587)
            · exact ok_root_0_8_8_b27_b4
            · exact ok_root_0_8_8_b27_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix640)
            · exact ok_root_0_8_8_b27_b6
            · exact ok_root_0_8_8_b27_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix797)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix734)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix702)
            · exact ok_root_0_8_8_b27_b8
            · exact ok_root_0_8_8_b27_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix764)
            · exact ok_root_0_8_8_b27_b10
            · exact ok_root_0_8_8_b27_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix842)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix825)
            · exact ok_root_0_8_8_b27_b12
            · exact ok_root_0_8_8_b27_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix875)
            · exact ok_root_0_8_8_b27_b14
            · exact ok_root_0_8_8_b27_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1160)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1038)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix973)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix940)
            · exact ok_root_0_8_8_b27_b16
            · exact ok_root_0_8_8_b27_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1005)
            · exact ok_root_0_8_8_b27_b18
            · exact ok_root_0_8_8_b27_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1094)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1063)
            · exact ok_root_0_8_8_b27_b20
            · exact ok_root_0_8_8_b27_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1127)
            · exact ok_root_0_8_8_b27_b22
            · exact ok_root_0_8_8_b27_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1292)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1226)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1193)
            · exact ok_root_0_8_8_b27_b24
            · exact ok_root_0_8_8_b27_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1259)
            · exact ok_root_0_8_8_b27_b26
            · exact ok_root_0_8_8_b27_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1357)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1325)
            · exact ok_root_0_8_8_b27_b28
            · exact ok_root_0_8_8_b27_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1390)
            · exact ok_root_0_8_8_b27_b30
            · exact ok_root_0_8_8_b27_b31

theorem ok_root_0_8_8_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_9.r T2_5.r T3_0.r T4_8.l T5_8.l suffix1423 = some suffix1424 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_9.r T2_5.r T3_0.r T4_8.l T5_8.l ([2372070257732034566] ++ tail) = some tail from by
      intro tail
      rfl) suffix1424
  | decide +kernel

theorem ok_root_0_8_8_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_9.r T2_5.r T3_0.r T4_8.l T5_8.r suffix1424 = some suffix1425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_9.r T2_5.r T3_0.r T4_8.l T5_8.r ([2948714590241996806] ++ tail) = some tail from by
      intro tail
      rfl) suffix1425
  | decide +kernel

theorem ok_root_0_8_8_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_9.r T2_5.r T3_0.r T4_8.r T5_8.l suffix1425 = some suffix1431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_9.r T2_5.r T3_0.r T4_8.r T5_8.l ([0, 756109814683787270, 5, 1, 1921438028093218822, 1426174362371788806] ++ tail) = some tail from by
      intro tail
      rfl) suffix1431
  | decide +kernel

theorem ok_root_0_8_8_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_9.r T2_5.r T3_0.r T4_8.r T5_8.r suffix1431 = some suffix1546 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_9.r T2_5.r T3_0.r T4_8.r T5_8.r ([0, 1787353989565300742, 2724172005991441254, 1125896894505017598, 2616587196269229898, 1382064134177517790, 13, 396303786504614622, 2372275506880600610, 2570176310511460358, 4142177817485004806, 0, 17, 17, 17, 1, 1859183137971671046, 1183678894057553926, 1562341437871656966, 17, 1, 1, 1, 1, 1, 2507222886678360070, 1, 0, 17, 17, 17, 17, 2850202855346794742, 3853621571977205578, 2823190387504444466, 3380401400993372602, 17, 17, 3763621405278810118, 4285352762607068730, 3898668232654009062, 9, 4087721707303702534, 4231036621907187586, 3862304763193750642, 3762601091735988618, 3799421047501861854, 9, 2533856572685348870, 4105215784068723730, 0, 1300622564484177926, 1706130616975192070, 927052579663360006, 1301237598454280262, 5, 5, 1940335311477272966, 5, 1588948541739364630, 5, 1363760021363487542, 5, 5, 5, 1, 2524990419577933830, 1678507711063277574, 2391, 1, 1, 2732410830480994350, 5, 2560869146153627654, 1489303458253336582, 2407, 5, 5, 5, 5, 0, 2768610150401962958, 3781185531191113986, 2723526058140759714, 3371147700680792762, 2903590707384022014, 13, 2885514958894790130, 3425313869713168770, 2723147431888811546, 3717800738844293778, 2669034115939956882, 3352895635861158826, 5, 13, 2840197358845687650, 3416113001793215082, 3934150371320001254, 4158714913150531810, 2391, 3735376994853866082, 3673126216447030094, 4068906575760840674, 3727081695069861234, 3708566271394257250, 3735587161295025578, 4086410856709413426, 2407, 3717168910499347266, 3573756590374778162, 4023659318635854098, 3600681653782968090, 3699391791753378346, 2777156692830319014, 3573774658454665114] ++ tail) = some tail from by
      intro tail
      rfl) suffix1546
  | decide +kernel

theorem ok_root_0_8_8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_5.v).add T3_0.v).add T4_8.v).add T5_8.v) T1_9 T2_5 T3_0 T4_8 T5_8 suffix9 = some suffix1546 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_9 T2_5 T3_0 T4_8 T5_8 suffix10 = some suffix1546
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix50)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix20)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix20)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix14)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix11)
            · exact ok_root_0_8_8_b0
            · exact ok_root_0_8_8_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix15)
            · exact ok_root_0_8_8_b2
            · exact ok_root_0_8_8_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix20)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix20)
            · exact ok_root_0_8_8_b4
            · exact ok_root_0_8_8_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix20)
            · exact ok_root_0_8_8_b6
            · exact ok_root_0_8_8_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix48)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix27)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix21)
            · exact ok_root_0_8_8_b8
            · exact ok_root_0_8_8_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix28)
            · exact ok_root_0_8_8_b10
            · exact ok_root_0_8_8_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix48)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix48)
            · exact ok_root_0_8_8_b12
            · exact ok_root_0_8_8_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix49)
            · exact ok_root_0_8_8_b14
            · exact ok_root_0_8_8_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix225)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix221)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix65)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix51)
            · exact ok_root_0_8_8_b16
            · exact ok_root_0_8_8_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix75)
            · exact ok_root_0_8_8_b18
            · exact ok_root_0_8_8_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix221)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix221)
            · exact ok_root_0_8_8_b20
            · exact ok_root_0_8_8_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix222)
            · exact ok_root_0_8_8_b22
            · exact ok_root_0_8_8_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1423)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix402)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix237)
            · exact ok_root_0_8_8_b24
            · exact ok_root_0_8_8_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix429)
            · exact ok_root_0_8_8_b26
            · exact ok_root_0_8_8_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1425)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1424)
            · exact ok_root_0_8_8_b28
            · exact ok_root_0_8_8_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1431)
            · exact ok_root_0_8_8_b30
            · exact ok_root_0_8_8_b31

theorem ok_root_0_8_9_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.l.v).add T4_8.l.v).add T5_9.l.v) T1_9.l T2_5.l T3_0.l T4_8.l T5_9.l suffix1547 = some suffix1548 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.l.v).add T4_8.l.v).add T5_9.l.v) T1_9.l T2_5.l T3_0.l T4_8.l T5_9.l ([2787028888097576650] ++ tail) = some tail from by
      intro tail
      rfl) suffix1548
  | decide +kernel

theorem ok_root_0_8_9_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.l.v).add T4_8.l.v).add T5_9.r.v) T1_9.l T2_5.l T3_0.l T4_8.l T5_9.r suffix1548 = some suffix1548 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.l.v).add T4_8.l.v).add T5_9.r.v) T1_9.l T2_5.l T3_0.l T4_8.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1548
  | decide +kernel

theorem ok_root_0_8_9_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.l.v).add T4_8.r.v).add T5_9.l.v) T1_9.l T2_5.l T3_0.l T4_8.r T5_9.l suffix1548 = some suffix1549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.l.v).add T4_8.r.v).add T5_9.l.v) T1_9.l T2_5.l T3_0.l T4_8.r T5_9.l ([2319332366100732866] ++ tail) = some tail from by
      intro tail
      rfl) suffix1549
  | decide +kernel

theorem ok_root_0_8_9_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.l.v).add T4_8.r.v).add T5_9.r.v) T1_9.l T2_5.l T3_0.l T4_8.r T5_9.r suffix1549 = some suffix1549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.l.v).add T4_8.r.v).add T5_9.r.v) T1_9.l T2_5.l T3_0.l T4_8.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1549
  | decide +kernel

theorem ok_root_0_8_9_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.r.v).add T4_8.l.v).add T5_9.l.v) T1_9.l T2_5.l T3_0.r T4_8.l T5_9.l suffix1549 = some suffix1549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.r.v).add T4_8.l.v).add T5_9.l.v) T1_9.l T2_5.l T3_0.r T4_8.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1549
  | decide +kernel

theorem ok_root_0_8_9_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.r.v).add T4_8.l.v).add T5_9.r.v) T1_9.l T2_5.l T3_0.r T4_8.l T5_9.r suffix1549 = some suffix1549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.r.v).add T4_8.l.v).add T5_9.r.v) T1_9.l T2_5.l T3_0.r T4_8.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1549
  | decide +kernel

theorem ok_root_0_8_9_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.r.v).add T4_8.r.v).add T5_9.l.v) T1_9.l T2_5.l T3_0.r T4_8.r T5_9.l suffix1549 = some suffix1549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.r.v).add T4_8.r.v).add T5_9.l.v) T1_9.l T2_5.l T3_0.r T4_8.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1549
  | decide +kernel

theorem ok_root_0_8_9_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.r.v).add T4_8.r.v).add T5_9.r.v) T1_9.l T2_5.l T3_0.r T4_8.r T5_9.r suffix1549 = some suffix1549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.r.v).add T4_8.r.v).add T5_9.r.v) T1_9.l T2_5.l T3_0.r T4_8.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1549
  | decide +kernel

theorem ok_root_0_8_9_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.l.v).add T4_8.l.v).add T5_9.l.v) T1_9.l T2_5.r T3_0.l T4_8.l T5_9.l suffix1549 = some suffix1550 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.l.v).add T4_8.l.v).add T5_9.l.v) T1_9.l T2_5.r T3_0.l T4_8.l T5_9.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1550
  | decide +kernel

theorem ok_root_0_8_9_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.l.v).add T4_8.l.v).add T5_9.r.v) T1_9.l T2_5.r T3_0.l T4_8.l T5_9.r suffix1550 = some suffix1550 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.l.v).add T4_8.l.v).add T5_9.r.v) T1_9.l T2_5.r T3_0.l T4_8.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1550
  | decide +kernel

theorem ok_root_0_8_9_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.l.v).add T4_8.r.v).add T5_9.l.v) T1_9.l T2_5.r T3_0.l T4_8.r T5_9.l suffix1550 = some suffix1558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.l.v).add T4_8.r.v).add T5_9.l.v) T1_9.l T2_5.r T3_0.l T4_8.r T5_9.l ([0, 1247026514391407266, 612485588502855422, 13, 1634327284034538870, 1354387227246316434, 620806262829944806, 1660715563118464398] ++ tail) = some tail from by
      intro tail
      rfl) suffix1558
  | decide +kernel

theorem ok_root_0_8_9_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.l.v).add T4_8.r.v).add T5_9.r.v) T1_9.l T2_5.r T3_0.l T4_8.r T5_9.r suffix1558 = some suffix1558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.l.v).add T4_8.r.v).add T5_9.r.v) T1_9.l T2_5.r T3_0.l T4_8.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1558
  | decide +kernel

theorem ok_root_0_8_9_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.r.v).add T4_8.l.v).add T5_9.l.v) T1_9.l T2_5.r T3_0.r T4_8.l T5_9.l suffix1558 = some suffix1558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.r.v).add T4_8.l.v).add T5_9.l.v) T1_9.l T2_5.r T3_0.r T4_8.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1558
  | decide +kernel

theorem ok_root_0_8_9_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.r.v).add T4_8.l.v).add T5_9.r.v) T1_9.l T2_5.r T3_0.r T4_8.l T5_9.r suffix1558 = some suffix1558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.r.v).add T4_8.l.v).add T5_9.r.v) T1_9.l T2_5.r T3_0.r T4_8.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1558
  | decide +kernel

theorem ok_root_0_8_9_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.r.v).add T4_8.r.v).add T5_9.l.v) T1_9.l T2_5.r T3_0.r T4_8.r T5_9.l suffix1558 = some suffix1559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.r.v).add T4_8.r.v).add T5_9.l.v) T1_9.l T2_5.r T3_0.r T4_8.r T5_9.l ([2624261582643153834] ++ tail) = some tail from by
      intro tail
      rfl) suffix1559
  | decide +kernel

theorem ok_root_0_8_9_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.r.v).add T4_8.r.v).add T5_9.r.v) T1_9.l T2_5.r T3_0.r T4_8.r T5_9.r suffix1559 = some suffix1559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.r.v).add T4_8.r.v).add T5_9.r.v) T1_9.l T2_5.r T3_0.r T4_8.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1559
  | decide +kernel

theorem ok_root_0_8_9_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.l.v).add T4_8.l.v).add T5_9.l.v) T1_9.r T2_5.l T3_0.l T4_8.l T5_9.l suffix1559 = some suffix1562 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.l.v).add T4_8.l.v).add T5_9.l.v) T1_9.r T2_5.l T3_0.l T4_8.l T5_9.l ([0, 2741549844908250178, 3799333460221432326] ++ tail) = some tail from by
      intro tail
      rfl) suffix1562
  | decide +kernel

theorem ok_root_0_8_9_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.l.v).add T4_8.l.v).add T5_9.r.v) T1_9.r T2_5.l T3_0.l T4_8.l T5_9.r suffix1562 = some suffix1562 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.l.v).add T4_8.l.v).add T5_9.r.v) T1_9.r T2_5.l T3_0.l T4_8.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1562
  | decide +kernel

theorem ok_root_0_8_9_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.l.v).add T4_8.r.v).add T5_9.l.v) T1_9.r T2_5.l T3_0.l T4_8.r T5_9.l suffix1562 = some suffix1571 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.l.v).add T4_8.r.v).add T5_9.l.v) T1_9.r T2_5.l T3_0.l T4_8.r T5_9.l ([0, 2597589060075657130, 5, 3593868197340272418, 3355178385675771214, 3466032425971226386, 5, 4610429742045976082, 4204939378411928386] ++ tail) = some tail from by
      intro tail
      rfl) suffix1571
  | decide +kernel

theorem ok_root_0_8_9_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.l.v).add T4_8.r.v).add T5_9.r.v) T1_9.r T2_5.l T3_0.l T4_8.r T5_9.r suffix1571 = some suffix1572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.l.v).add T4_8.r.v).add T5_9.r.v) T1_9.r T2_5.l T3_0.l T4_8.r T5_9.r ([4150833378897174046] ++ tail) = some tail from by
      intro tail
      rfl) suffix1572
  | decide +kernel

theorem ok_root_0_8_9_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.r.v).add T4_8.l.v).add T5_9.l.v) T1_9.r T2_5.l T3_0.r T4_8.l T5_9.l suffix1572 = some suffix1572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.r.v).add T4_8.l.v).add T5_9.l.v) T1_9.r T2_5.l T3_0.r T4_8.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1572
  | decide +kernel

theorem ok_root_0_8_9_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.r.v).add T4_8.l.v).add T5_9.r.v) T1_9.r T2_5.l T3_0.r T4_8.l T5_9.r suffix1572 = some suffix1572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.r.v).add T4_8.l.v).add T5_9.r.v) T1_9.r T2_5.l T3_0.r T4_8.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1572
  | decide +kernel

theorem ok_root_0_8_9_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.r.v).add T4_8.r.v).add T5_9.l.v) T1_9.r T2_5.l T3_0.r T4_8.r T5_9.l suffix1572 = some suffix1573 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.r.v).add T4_8.r.v).add T5_9.l.v) T1_9.r T2_5.l T3_0.r T4_8.r T5_9.l ([4412688600082925858] ++ tail) = some tail from by
      intro tail
      rfl) suffix1573
  | decide +kernel

theorem ok_root_0_8_9_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.r.v).add T4_8.r.v).add T5_9.r.v) T1_9.r T2_5.l T3_0.r T4_8.r T5_9.r suffix1573 = some suffix1573 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.r.v).add T4_8.r.v).add T5_9.r.v) T1_9.r T2_5.l T3_0.r T4_8.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1573
  | decide +kernel

theorem ok_root_0_8_9_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.l.v).add T4_8.l.v).add T5_9.l.v) T1_9.r T2_5.r T3_0.l T4_8.l T5_9.l suffix1573 = some suffix1581 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.l.v).add T4_8.l.v).add T5_9.l.v) T1_9.r T2_5.r T3_0.l T4_8.l T5_9.l ([0, 2696064547811264138, 13, 2641413966321576226, 4077632295732401362, 4609583828281762850, 4553530657998301458, 4122394554855360586] ++ tail) = some tail from by
      intro tail
      rfl) suffix1581
  | decide +kernel

theorem ok_root_0_8_9_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.l.v).add T4_8.l.v).add T5_9.r.v) T1_9.r T2_5.r T3_0.l T4_8.l T5_9.r suffix1581 = some suffix1581 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.l.v).add T4_8.l.v).add T5_9.r.v) T1_9.r T2_5.r T3_0.l T4_8.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1581
  | decide +kernel

theorem ok_root_0_8_9_b26_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_9.r.l T2_5.r.l T3_0.l.l T4_8.r.l T5_9.l.l suffix1582 = some suffix1604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_9.r.l T2_5.r.l T3_0.l.l T4_8.r.l T5_9.l.l ([0, 5, 5, 13, 1116888438051461610, 1309413534296135954, 881813582512217278, 13, 1273889781676665666, 13, 5, 5, 2931064911679911482, 2885748401163475874, 5, 2560455765802367682, 5, 2479207107967065446, 5, 2822191269493115146, 3047415230440693614, 3591445499654254590] ++ tail) = some tail from by
      intro tail
      rfl) suffix1604
  | decide +kernel

theorem ok_root_0_8_9_b26_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_9.r.l T2_5.r.l T3_0.l.l T4_8.r.l T5_9.l.r suffix1604 = some suffix1605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_9.r.l T2_5.r.l T3_0.l.l T4_8.r.l T5_9.l.r ([3817196532189519870] ++ tail) = some tail from by
      intro tail
      rfl) suffix1605
  | decide +kernel

theorem ok_root_0_8_9_b26_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_9.r.l T2_5.r.l T3_0.l.l T4_8.r.r T5_9.l.l suffix1605 = some suffix1629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_9.r.l T2_5.r.l T3_0.l.l T4_8.r.r T5_9.l.l ([0, 5, 5, 936744976057081382, 5, 5, 5, 918351812720664574, 2155747093960077310, 1327441609856393214, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3246088837935406594, 5, 2578400793024413694, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1629
  | decide +kernel

theorem ok_root_0_8_9_b26_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_9.r.l T2_5.r.l T3_0.l.l T4_8.r.r T5_9.l.r suffix1629 = some suffix1630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_9.r.l T2_5.r.l T3_0.l.l T4_8.r.r T5_9.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1630
  | decide +kernel

theorem ok_root_0_8_9_b26_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_9.r.l T2_5.r.l T3_0.l.r T4_8.r.l T5_9.l.l suffix1630 = some suffix1639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_9.r.l T2_5.r.l T3_0.l.r T4_8.r.l T5_9.l.l ([0, 13, 13, 13, 3165252090010077562, 13, 3047503190550702858, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1639
  | decide +kernel

theorem ok_root_0_8_9_b26_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_9.r.l T2_5.r.l T3_0.l.r T4_8.r.l T5_9.l.r suffix1639 = some suffix1639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_9.r.l T2_5.r.l T3_0.l.r T4_8.r.l T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1639
  | decide +kernel

theorem ok_root_0_8_9_b26_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_9.r.l T2_5.r.l T3_0.l.r T4_8.r.r T5_9.l.l suffix1639 = some suffix1661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_9.r.l T2_5.r.l T3_0.l.r T4_8.r.r T5_9.l.l ([0, 17, 17, 1670127382576696430, 1544070787326038014, 2389934256343142398, 17, 17, 3435696953358430206, 3691131766767489022, 2930419928053043198, 5, 17, 17, 3227638558653116414, 3564643837473075198, 2893968678160445438, 3280820969511055358, 3299757544828816518, 13, 3065254572171316678, 3362061327998021238] ++ tail) = some tail from by
      intro tail
      rfl) suffix1661
  | decide +kernel

theorem ok_root_0_8_9_b26_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_9.r.l T2_5.r.l T3_0.l.r T4_8.r.r T5_9.l.r suffix1661 = some suffix1662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_9.r.l T2_5.r.l T3_0.l.r T4_8.r.r T5_9.l.r ([3628081131558604798] ++ tail) = some tail from by
      intro tail
      rfl) suffix1662
  | decide +kernel

theorem ok_root_0_8_9_b26_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_9.r.l T2_5.r.r T3_0.l.l T4_8.r.l T5_9.l.l suffix1662 = some suffix1680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_9.r.l T2_5.r.r T3_0.l.l T4_8.r.l T5_9.l.l ([0, 13, 665406999559053198, 13, 13, 980087183833755646, 13, 2703883905140080358, 2550780452772651006, 3162988620693774334, 13, 2947597226443583486, 3451499616554110974, 2703426507364446206, 2568504408003489790, 13, 2884115960256655358, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1680
  | decide +kernel

theorem ok_root_0_8_9_b26_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_9.r.l T2_5.r.r T3_0.l.l T4_8.r.l T5_9.l.r suffix1680 = some suffix1681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_9.r.l T2_5.r.r T3_0.l.l T4_8.r.l T5_9.l.r ([3519264099476484094] ++ tail) = some tail from by
      intro tail
      rfl) suffix1681
  | decide +kernel

theorem ok_root_0_8_9_b26_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_9.r.l T2_5.r.r T3_0.l.l T4_8.r.r T5_9.l.l suffix1681 = some suffix1702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_9.r.l T2_5.r.r T3_0.l.l T4_8.r.r T5_9.l.l ([0, 1079290632717524990, 1, 1219380512441274366, 2236451169953771518, 1471165212753653758, 1, 1, 1444072327558983678, 1, 2460761871666970622, 1, 1, 2844423758738431998, 3199325134055297022, 2596133484595900414, 1, 1, 2721996092703879166, 3190115512925163518, 2622926212109684734] ++ tail) = some tail from by
      intro tail
      rfl) suffix1702
  | decide +kernel

theorem ok_root_0_8_9_b26_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_9.r.l T2_5.r.r T3_0.l.l T4_8.r.r T5_9.l.r suffix1702 = some suffix1703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_9.r.l T2_5.r.r T3_0.l.l T4_8.r.r T5_9.l.r ([3154596713572102142] ++ tail) = some tail from by
      intro tail
      rfl) suffix1703
  | decide +kernel

theorem ok_root_0_8_9_b26_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_9.r.l T2_5.r.r T3_0.l.r T4_8.r.l T5_9.l.l suffix1703 = some suffix1706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_9.r.l T2_5.r.r T3_0.l.r T4_8.r.l T5_9.l.l ([0, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1706
  | decide +kernel

theorem ok_root_0_8_9_b26_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_9.r.l T2_5.r.r T3_0.l.r T4_8.r.l T5_9.l.r suffix1706 = some suffix1706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_9.r.l T2_5.r.r T3_0.l.r T4_8.r.l T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1706
  | decide +kernel

theorem ok_root_0_8_9_b26_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_9.r.l T2_5.r.r T3_0.l.r T4_8.r.r T5_9.l.l suffix1706 = some suffix1728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_9.r.l T2_5.r.r T3_0.l.r T4_8.r.r T5_9.l.l ([0, 13, 1705703360271101950, 13, 13, 13, 1831417113133862910, 13, 3109973265345867774, 3492287124758335486, 2875611077488562174, 3271584943005831166, 13, 3082987341085511270, 3370857317941235390, 3055551889416089598, 13, 2884345499134373886, 3271391334478712830, 13, 3100746532638457574, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1728
  | decide +kernel

theorem ok_root_0_8_9_b26_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_9.r.l T2_5.r.r T3_0.l.r T4_8.r.r T5_9.l.r suffix1728 = some suffix1729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_9.r.l T2_5.r.r T3_0.l.r T4_8.r.r T5_9.l.r ([3510512457785405438] ++ tail) = some tail from by
      intro tail
      rfl) suffix1729
  | decide +kernel

theorem ok_root_0_8_9_b26_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_9.r.r T2_5.r.l T3_0.l.l T4_8.r.l T5_9.l.l suffix1729 = some suffix1749 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_9.r.r T2_5.r.l T3_0.l.l T4_8.r.l T5_9.l.l ([0, 5, 5, 4609127955745552154, 4473853604486192134, 5, 4130669552730119002, 5, 5, 4608546910651034098, 21, 4609650558629034482, 4554156950707777534, 21, 5, 4607409719098178274, 5, 21, 4607866814109609086, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1749
  | decide +kernel

theorem ok_root_0_8_9_b26_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_9.r.r T2_5.r.l T3_0.l.l T4_8.r.l T5_9.l.r suffix1749 = some suffix1750 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_9.r.r T2_5.r.l T3_0.l.l T4_8.r.l T5_9.l.r ([4608740608650362590] ++ tail) = some tail from by
      intro tail
      rfl) suffix1750
  | decide +kernel

theorem ok_root_0_8_9_b26_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_9.r.r T2_5.r.l T3_0.l.l T4_8.r.r T5_9.l.l suffix1750 = some suffix1768 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_9.r.r T2_5.r.l T3_0.l.l T4_8.r.r T5_9.l.l ([0, 5, 5, 5, 5, 5, 2371, 5, 3464810093056155646, 5, 5, 5, 5, 5, 4607788017968136030, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1768
  | decide +kernel

theorem ok_root_0_8_9_b26_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_9.r.r T2_5.r.l T3_0.l.l T4_8.r.r T5_9.l.r suffix1768 = some suffix1769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_9.r.r T2_5.r.l T3_0.l.l T4_8.r.r T5_9.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1769
  | decide +kernel

theorem ok_root_0_8_9_b26_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_9.r.r T2_5.r.l T3_0.l.r T4_8.r.l T5_9.l.l suffix1769 = some suffix1780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_9.r.r T2_5.r.l T3_0.l.r T4_8.r.l T5_9.l.l ([0, 21, 4609479531245914658, 4609848240801327234, 4609188139966752818, 2371, 4608634869489061502, 4609443276732381794, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1780
  | decide +kernel

theorem ok_root_0_8_9_b26_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_9.r.r T2_5.r.l T3_0.l.r T4_8.r.l T5_9.l.r suffix1780 = some suffix1781 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_9.r.r T2_5.r.l T3_0.l.r T4_8.r.l T5_9.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1781
  | decide +kernel

theorem ok_root_0_8_9_b26_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_9.r.r T2_5.r.l T3_0.l.r T4_8.r.r T5_9.l.l suffix1781 = some suffix1812 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_9.r.r T2_5.r.l T3_0.l.r T4_8.r.r T5_9.l.l ([0, 4249033900675009918, 5, 3645490364503273046, 5, 3988114843602553626, 3555646597928897606, 3663477867928317262, 2371, 4104320269036556062, 2371, 3735122208802631478, 3924782759094594566, 3951523002140978494, 3537420904208575702, 3645296197622754710, 4527518910132767870, 21, 5, 5, 21, 3843411253596670954, 21, 4401180333997444414, 21, 3950996473509359086, 5, 4176422109828148106, 21, 3816213562173541470, 3825123935685496102] ++ tail) = some tail from by
      intro tail
      rfl) suffix1812
  | decide +kernel

theorem ok_root_0_8_9_b26_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_9.r.r T2_5.r.l T3_0.l.r T4_8.r.r T5_9.l.r suffix1812 = some suffix1813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_9.r.r T2_5.r.l T3_0.l.r T4_8.r.r T5_9.l.r ([4050734298546441934] ++ tail) = some tail from by
      intro tail
      rfl) suffix1813
  | decide +kernel

theorem ok_root_0_8_9_b26_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_9.r.r T2_5.r.r T3_0.l.l T4_8.r.l T5_9.l.l suffix1813 = some suffix1836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_9.r.r T2_5.r.r T3_0.l.l T4_8.r.l T5_9.l.l ([0, 4472080600085782214, 3851112260479410174, 5, 4607979132676877502, 4607900267719823062, 4608818666866699442, 4265776843381624830, 4057749167585726318, 3643875990848040958, 4607477419931529014, 4031395874094419966, 4085518388802064382, 4436052669862292574, 4382009825958756038, 4607584643747490658, 4607514669506588150, 4607558503598968654, 4156829200706735390, 4129807903136935670, 4607250142840671494, 4607188947567497030, 4580325610481397758] ++ tail) = some tail from by
      intro tail
      rfl) suffix1836
  | decide +kernel

theorem ok_root_0_8_9_b26_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_9.r.r T2_5.r.r T3_0.l.l T4_8.r.l T5_9.l.r suffix1836 = some suffix1837 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_9.r.r T2_5.r.r T3_0.l.l T4_8.r.l T5_9.l.r ([4400901896724131838] ++ tail) = some tail from by
      intro tail
      rfl) suffix1837
  | decide +kernel

theorem ok_root_0_8_9_b26_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_9.r.r T2_5.r.r T3_0.l.l T4_8.r.r T5_9.l.l suffix1837 = some suffix1866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_9.r.r T2_5.r.r T3_0.l.l T4_8.r.r T5_9.l.l ([0, 3414676787471917054, 5, 5, 1, 3942427329006936010, 3860690809390575614, 3388046314399092734, 5, 3342478180976005118, 1, 1, 3608374726614568958, 3788492323229052926, 3342842986216689662, 1, 5, 5, 5, 4472450987081273342, 4319530677920215038, 3968434968586276862, 5, 3940850438702706686, 3643947183449894910, 4238201941825040382, 4202348946306863102, 3869232399604289534, 3941369020939898878] ++ tail) = some tail from by
      intro tail
      rfl) suffix1866
  | decide +kernel

theorem ok_root_0_8_9_b26_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_9.r.r T2_5.r.r T3_0.l.l T4_8.r.r T5_9.l.r suffix1866 = some suffix1867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_9.r.r T2_5.r.r T3_0.l.l T4_8.r.r T5_9.l.r ([3860888446781730814] ++ tail) = some tail from by
      intro tail
      rfl) suffix1867
  | decide +kernel

theorem ok_root_0_8_9_b26_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_9.r.r T2_5.r.r T3_0.l.r T4_8.r.l T5_9.l.l suffix1867 = some suffix1885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_9.r.r T2_5.r.r T3_0.l.r T4_8.r.l T5_9.l.l ([0, 13, 4492476974414305686, 4527279624620986214, 13, 13, 4527081145592934342, 13, 13, 21, 4608006666240388238, 21, 4590418405536688978, 4607777366929632210, 4607707375563484646, 4463706613922287262, 4455112375773707350, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1885
  | decide +kernel

theorem ok_root_0_8_9_b26_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_9.r.r T2_5.r.r T3_0.l.r T4_8.r.l T5_9.l.r suffix1885 = some suffix1886 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_9.r.r T2_5.r.r T3_0.l.r T4_8.r.l T5_9.l.r ([4608484691813896086] ++ tail) = some tail from by
      intro tail
      rfl) suffix1886
  | decide +kernel

theorem ok_root_0_8_9_b26_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_9.r.r T2_5.r.r T3_0.l.r T4_8.r.r T5_9.l.l suffix1886 = some suffix1919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_9.r.r T2_5.r.r T3_0.l.r T4_8.r.r T5_9.l.l ([0, 2371, 4023053010985889630, 2371, 3707924534559436638, 3861468322607181014, 3897294985580064174, 3528211231605787990, 3636130557024660958, 3905844779407609774, 3959835370176466838, 3554714023090163614, 3689751686116716406, 3807196308401253774, 13, 3519019185548742094, 3635980928954166806, 4283879786392038894, 4184844514925432438, 3896768353869311582, 3905775458634788518, 4104170829945252934, 21, 3789024675433336030, 3806977484111711598, 4193631683005910654, 4121662041308196542, 3860576657330998974, 3878634984765968078, 4049960371210603750, 4004906851470175614, 3770851818400607566, 3788839837220859310] ++ tail) = some tail from by
      intro tail
      rfl) suffix1919
  | decide +kernel

theorem ok_root_0_8_9_b26_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_9.r.r T2_5.r.r T3_0.l.r T4_8.r.r T5_9.l.r suffix1919 = some suffix1920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_9.r.r T2_5.r.r T3_0.l.r T4_8.r.r T5_9.l.r ([3942216770082983710] ++ tail) = some tail from by
      intro tail
      rfl) suffix1920
  | decide +kernel

theorem ok_root_0_8_9_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.l.v).add T4_8.r.v).add T5_9.l.v) T1_9.r T2_5.r T3_0.l T4_8.r T5_9.l suffix1581 = some suffix1920 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_9.r T2_5.r T3_0.l T4_8.r T5_9.l suffix1582 = some suffix1920
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1729)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1662)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1630)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1605)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1604)
            · exact ok_root_0_8_9_b26_b0
            · exact ok_root_0_8_9_b26_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1629)
            · exact ok_root_0_8_9_b26_b2
            · exact ok_root_0_8_9_b26_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1639)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1639)
            · exact ok_root_0_8_9_b26_b4
            · exact ok_root_0_8_9_b26_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1661)
            · exact ok_root_0_8_9_b26_b6
            · exact ok_root_0_8_9_b26_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1703)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1681)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1680)
            · exact ok_root_0_8_9_b26_b8
            · exact ok_root_0_8_9_b26_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1702)
            · exact ok_root_0_8_9_b26_b10
            · exact ok_root_0_8_9_b26_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1706)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1706)
            · exact ok_root_0_8_9_b26_b12
            · exact ok_root_0_8_9_b26_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1728)
            · exact ok_root_0_8_9_b26_b14
            · exact ok_root_0_8_9_b26_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1813)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1769)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1750)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1749)
            · exact ok_root_0_8_9_b26_b16
            · exact ok_root_0_8_9_b26_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1768)
            · exact ok_root_0_8_9_b26_b18
            · exact ok_root_0_8_9_b26_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1781)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1780)
            · exact ok_root_0_8_9_b26_b20
            · exact ok_root_0_8_9_b26_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1812)
            · exact ok_root_0_8_9_b26_b22
            · exact ok_root_0_8_9_b26_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1867)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1837)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1836)
            · exact ok_root_0_8_9_b26_b24
            · exact ok_root_0_8_9_b26_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1866)
            · exact ok_root_0_8_9_b26_b26
            · exact ok_root_0_8_9_b26_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1886)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1885)
            · exact ok_root_0_8_9_b26_b28
            · exact ok_root_0_8_9_b26_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1919)
            · exact ok_root_0_8_9_b26_b30
            · exact ok_root_0_8_9_b26_b31


end MUB6Joint.Seed0Native.Slab09_05
