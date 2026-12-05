import MUB6Joint.FirstArithmetic.Parts.Slab10_03.Part001

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab10_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_0_5_5_b23_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.r.l.v) T1_10.r.r T2_3.l.r T3_0.r.r T4_5.r.r T5_5.r.l suffix2564 = some suffix2595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.r.l.v) T1_10.r.r T2_3.l.r T3_0.r.r T4_5.r.r T5_5.r.l ([0, 3809093897965642986, 4168963967837823950, 3728663432687170054, 17, 3511447252694402618, 9, 3408335812450247722, 17, 4609489808655286510, 4609885714180964870, 3989067291673837574, 4412009445746360326, 4609458992277463378, 4258393785465676710, 3871665803327676830, 4285706294249447774, 3827099302813378162, 9, 17, 17, 9, 3511847943077635522, 4286013388705580282, 4483890314513408982, 4304534597650276854, 4547231663265751430, 3925382362298459722, 9, 3898730977829757978, 4213692470222971710] ++ tail) = some tail from by
      intro tail
      rfl) suffix2595
  | decide +kernel

theorem ok_root_0_5_5_b23_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.r.r.v) T1_10.r.r T2_3.l.r T3_0.r.r T4_5.r.r T5_5.r.r suffix2595 = some suffix2596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.r.r.v) T1_10.r.r T2_3.l.r T3_0.r.r T4_5.r.r T5_5.r.r ([3808324587719426814] ++ tail) = some tail from by
      intro tail
      rfl) suffix2596
  | decide +kernel

theorem ok_root_0_5_5_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_0.r.v).add T4_5.r.v).add T5_5.r.v) T1_10.r T2_3.l T3_0.r T4_5.r T5_5.r suffix2306 = some suffix2596 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_10.r T2_3.l T3_0.r T4_5.r T5_5.r suffix2307 = some suffix2596
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2478)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2353)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2336)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2334)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2333)
            · exact ok_root_0_5_5_b23_b0
            · exact ok_root_0_5_5_b23_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2335)
            · exact ok_root_0_5_5_b23_b2
            · exact ok_root_0_5_5_b23_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2351)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2350)
            · exact ok_root_0_5_5_b23_b4
            · exact ok_root_0_5_5_b23_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2352)
            · exact ok_root_0_5_5_b23_b6
            · exact ok_root_0_5_5_b23_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2413)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2387)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2386)
            · exact ok_root_0_5_5_b23_b8
            · exact ok_root_0_5_5_b23_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2412)
            · exact ok_root_0_5_5_b23_b10
            · exact ok_root_0_5_5_b23_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2444)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2443)
            · exact ok_root_0_5_5_b23_b12
            · exact ok_root_0_5_5_b23_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2477)
            · exact ok_root_0_5_5_b23_b14
            · exact ok_root_0_5_5_b23_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2482)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2480)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2479)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2479)
            · exact ok_root_0_5_5_b23_b16
            · exact ok_root_0_5_5_b23_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2480)
            · exact ok_root_0_5_5_b23_b18
            · exact ok_root_0_5_5_b23_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2481)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2481)
            · exact ok_root_0_5_5_b23_b20
            · exact ok_root_0_5_5_b23_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2482)
            · exact ok_root_0_5_5_b23_b22
            · exact ok_root_0_5_5_b23_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2546)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2515)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2514)
            · exact ok_root_0_5_5_b23_b24
            · exact ok_root_0_5_5_b23_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2545)
            · exact ok_root_0_5_5_b23_b26
            · exact ok_root_0_5_5_b23_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2564)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2563)
            · exact ok_root_0_5_5_b23_b28
            · exact ok_root_0_5_5_b23_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2595)
            · exact ok_root_0_5_5_b23_b30
            · exact ok_root_0_5_5_b23_b31

theorem ok_root_0_5_5_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_0.l.v).add T4_5.l.v).add T5_5.l.v) T1_10.r T2_3.r T3_0.l T4_5.l T5_5.l suffix2596 = some suffix2653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_0.l.v).add T4_5.l.v).add T5_5.l.v) T1_10.r T2_3.r T3_0.l T4_5.l T5_5.l ([0, 13, 13, 2776557139070323114, 3690726290352056090, 13, 13, 13, 13, 13, 13, 13, 3092011422831823426, 3880070988454152234, 13, 13, 2605561090236304226, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3397376588476410282, 4320491366412060458, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2653
  | decide +kernel

theorem ok_root_0_5_5_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_0.l.v).add T4_5.l.v).add T5_5.r.v) T1_10.r T2_3.r T3_0.l T4_5.l T5_5.r suffix2653 = some suffix2671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_0.l.v).add T4_5.l.v).add T5_5.r.v) T1_10.r T2_3.r T3_0.l T4_5.l T5_5.r ([0, 13, 4483438989212550194, 13, 13, 13, 13, 21, 4555672504808547818, 21, 13, 4060223768963139514, 21, 13, 4608862909045810418, 13, 13, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2671
  | decide +kernel

theorem ok_root_0_5_5_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_0.l.v).add T4_5.r.v).add T5_5.l.v) T1_10.r T2_3.r T3_0.l T4_5.r T5_5.l suffix2671 = some suffix2813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_0.l.v).add T4_5.r.v).add T5_5.l.v) T1_10.r T2_3.r T3_0.l T4_5.r T5_5.l ([0, 4339587874444280054, 0, 510666981517773714, 754301251945581394, 465912176752610558, 241093801565121266, 0, 1983089076049765882, 3932927876003926022, 1, 1640568681189468242, 4031421135617782126, 1289878575631230298, 3100202737274159110, 13, 13, 2199595671611271010, 4608766444584067278, 1803825812652467226, 3519539163091091462, 2563, 2563, 2563, 2563, 2450728877629900314, 4499418175338180614, 3518659596906938374, 13, 13, 1856535944822785394, 3680265369461788678, 835991482670409522, 0, 1, 1142114065511908254, 2947820114744672262, 1, 1, 4238041919716864526, 2948292274704169290, 4609970977157002394, 4421243590483644422, 0, 709757519052991742, 493884925087898266, 7143432285171350, 394311567234502382, 7311223663185158, 169458222423235694, 13, 627945809473284866, 7723974490996510, 665464311602528078, 638496946163555298, 7521475213938582, 656083106218876926, 7627779865312734, 71016455306665590, 1042654240823307566, 844760921125149354, 13, 13, 565361341331770510, 0, 2551561876275497330, 4609434912613843910, 2002626096298112354, 4132494767669198854, 2563, 2563, 2563, 2563, 2721278591410464642, 4608172897099227742, 2334502771926606882, 3969212953288441862, 13, 4607820280117032146, 2563, 2563, 2885593507945954090, 4610033012025394674, 2354412461412587410, 4610535802714829214, 2563, 2563, 2563, 2563, 3046298128058329458, 4608916046146258066, 2614376550468679010, 4609181290784759854, 2591, 2591, 2591, 2591, 1444170645763275026, 0, 1759758473018479310, 3335560871451582470, 1228254187297617098, 3389559949050937350, 1300510530561118950, 2903347656607592454, 1, 1767296222446871430, 3433531463677501446, 1, 2102150400349050226, 3818013448055558150, 1759929313295079186, 4097368402971275270, 1741898031084606786, 3291136791800934406, 2308581879789482510, 3708831771863023622, 1957019049762772130, 3942798843968970758, 1831359228657275334, 3335138946699149318, 4608555501991215990, 2694375577692654130, 0, 13, 13, 13, 2423232922202727778, 4228886410032443422, 13, 4607856357866971990, 2856247307326596106, 4382941517915283462, 13, 13, 2657727562354394786, 4607628290951176534, 13, 13, 13, 4156828815696581118, 4463927018447888390] ++ tail) = some tail from by
      intro tail
      rfl) suffix2813
  | decide +kernel

theorem ok_root_0_5_5_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_0.l.v).add T4_5.r.v).add T5_5.r.v) T1_10.r T2_3.r T3_0.l T4_5.r T5_5.r suffix2813 = some suffix2859 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_0.l.v).add T4_5.r.v).add T5_5.r.v) T1_10.r T2_3.r T3_0.l T4_5.r T5_5.r ([0, 4357532955055382534, 4546551738255753222, 1, 1, 4527170256219697158, 4609848664085144190, 1, 0, 4609391760230499014, 21, 4483538180567457798, 4609241874244011058, 21, 4609489118465163518, 21, 4608670592624599526, 1, 1, 4608520672311907174, 21, 4608679921259970614, 1, 21, 21, 21, 21, 21, 21, 4609805648670966502, 21, 21, 21, 21, 1, 4608925197807690946, 21, 4609058006920274438, 21, 21, 4312612286756454406, 1, 4608872714581746086, 4608599743422546702, 4608969651222446414, 4302488181517033478] ++ tail) = some tail from by
      intro tail
      rfl) suffix2859
  | decide +kernel

theorem ok_root_0_5_5_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_0.r.v).add T4_5.l.v).add T5_5.l.v) T1_10.r T2_3.r T3_0.r T4_5.l T5_5.l suffix2859 = some suffix2872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_0.r.v).add T4_5.l.v).add T5_5.l.v) T1_10.r T2_3.r T3_0.r T4_5.l T5_5.l ([0, 1569381332493487270, 13, 591642816593006390, 2352444716742974450, 13, 2128021199960288438, 13, 1506137423215111910, 2956208541358992486, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2872
  | decide +kernel

theorem ok_root_0_5_5_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_0.r.v).add T4_5.l.v).add T5_5.r.v) T1_10.r T2_3.r T3_0.r T4_5.l T5_5.r suffix2872 = some suffix2879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_0.r.v).add T4_5.l.v).add T5_5.r.v) T1_10.r T2_3.r T3_0.r T4_5.l T5_5.r ([0, 13, 3753169752931735770, 13, 13, 4059687206169827898, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2879
  | decide +kernel

theorem ok_root_0_5_5_b30_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_0.r.l T4_5.r.l T5_5.l.l suffix2880 = some suffix2902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_0.r.l T4_5.r.l T5_5.l.l ([0, 6519102946463054, 231285243018439918, 6501906174184226, 21, 5920431968833014, 21, 6378683319421922, 212858059497311066, 6721288472997390, 168472007739133574, 6941753329929406, 6739245999533134, 6606939146448446, 6140042160885614, 6827343882235150, 6563246586703102, 13, 429329925953260346, 13, 6369809849699606, 176934626615856254] ++ tail) = some tail from by
      intro tail
      rfl) suffix2902
  | decide +kernel

theorem ok_root_0_5_5_b30_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_0.r.l T4_5.r.l T5_5.l.r suffix2902 = some suffix2935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_0.r.l T4_5.r.l T5_5.l.r ([0, 1261953613101865618, 3396457619630585162, 897809960575494002, 3036597699223228422, 986970023983234118, 2991125037068580730, 465138666028640618, 2567, 13, 13, 1423864753355314786, 3251745805421228038, 13, 13, 1112817028436531234, 2873513607469986630, 2563, 2563, 2563, 2563, 1424289778227141934, 2563, 2563, 2563, 13, 13, 1540984465657849746, 3850583508925739134, 13, 13, 1207321921154554266, 3359778946773152786] ++ tail) = some tail from by
      intro tail
      rfl) suffix2935
  | decide +kernel

theorem ok_root_0_5_5_b30_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_0.r.l T4_5.r.r T5_5.l.l suffix2935 = some suffix2944 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_0.r.l T4_5.r.r T5_5.l.l ([0, 6748720403941962, 7074656814663914, 7083066595265114, 9, 7030031911521302, 6906972718336826, 7206572397963714, 15192781087623882] ++ tail) = some tail from by
      intro tail
      rfl) suffix2944
  | decide +kernel

theorem ok_root_0_5_5_b30_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_0.r.l T4_5.r.r T5_5.l.r suffix2944 = some suffix2972 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_0.r.l T4_5.r.r T5_5.l.r ([0, 655223619216909482, 2479067375679717382, 520679495176651294, 2567, 2567, 61118595800400878, 2038023029352718342, 1, 879237757483738498, 2594880877023907846, 735699572493746934, 1, 2563, 2563, 538966667058508542, 2497671743479021574, 2567, 2567, 34325790943487218, 2571, 1307383384861058218, 3072706768832012294, 1, 960284855510918802, 3045056087288311814, 807783589170152382, 2631715181849690118] ++ tail) = some tail from by
      intro tail
      rfl) suffix2972
  | decide +kernel

theorem ok_root_0_5_5_b30_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_0.r.r T4_5.r.l T5_5.l.l suffix2972 = some suffix2994 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_0.r.r T4_5.r.l T5_5.l.l ([0, 21, 5806202775522878, 21, 6264333908986974, 21, 21, 21, 5529654394735694, 17, 21, 5973062162526110, 21, 6396129199746406, 5788532952944566, 21, 6229063369133486, 17, 17, 5599834118253942, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2994
  | decide +kernel

theorem ok_root_0_5_5_b30_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_0.r.r T4_5.r.l T5_5.l.r suffix2994 = some suffix3021 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_0.r.r T4_5.r.l T5_5.l.r ([0, 734478207897566622, 2729890127781296322, 5388715018369874, 2567, 779514650361331126, 5221739113643062, 2171471119985407826, 1405127919352650642, 770156231095335362, 2621364787367376218, 725085153134590658, 1207795938500337262, 3189309696494270994, 2567, 2567, 977681400238964670, 2955061363841432226, 2567, 2567, 1612293132651543814, 3170811813994428658, 950264743887379290, 3026591781740344906, 17, 968279339470527502, 2810445525009037218] ++ tail) = some tail from by
      intro tail
      rfl) suffix3021
  | decide +kernel

theorem ok_root_0_5_5_b30_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_0.r.r T4_5.r.r T5_5.l.l suffix3021 = some suffix3049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_0.r.r T4_5.r.r T5_5.l.l ([0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 6739769457208274, 21, 7039300434160258, 21, 6581422435388470, 21, 6880893291195146, 21, 6053537148857242, 6432310230419970, 17, 5912765108030494, 21, 6291478076844730] ++ tail) = some tail from by
      intro tail
      rfl) suffix3049
  | decide +kernel

theorem ok_root_0_5_5_b30_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_0.r.r T4_5.r.r T5_5.l.r suffix3049 = some suffix3082 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_0.r.r T4_5.r.r T5_5.l.r ([0, 6203500185364562, 2567, 6820025467930114, 1704528087349755910, 6009942820366730, 2575, 6591154923800450, 1253798946286989318, 518632947557046042, 2378197784026149118, 366140348460344458, 2172048897020555270, 112886674139822234, 2180074464094450590, 5548801342322178, 1919350454579998726, 2567, 2567, 2571, 2571, 2575, 2567, 2587, 2571, 563545661089364066, 2873356170909708686, 402116394690725234, 2505174656335396870, 103589040598219322, 2603219254522147938, 5381718507652882, 2342381136392081414] ++ tail) = some tail from by
      intro tail
      rfl) suffix3082
  | decide +kernel

theorem ok_root_0_5_5_b30_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_0.r.l T4_5.r.l T5_5.l.l suffix3082 = some suffix3083 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_0.r.l T4_5.r.l T5_5.l.l ([1351639488088771210] ++ tail) = some tail from by
      intro tail
      rfl) suffix3083
  | decide +kernel

theorem ok_root_0_5_5_b30_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_0.r.l T4_5.r.l T5_5.l.r suffix3083 = some suffix3084 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_0.r.l T4_5.r.l T5_5.l.r ([3296640364092749138] ++ tail) = some tail from by
      intro tail
      rfl) suffix3084
  | decide +kernel

theorem ok_root_0_5_5_b30_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_0.r.l T4_5.r.r T5_5.l.l suffix3084 = some suffix3084 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_0.r.l T4_5.r.r T5_5.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3084
  | decide +kernel

theorem ok_root_0_5_5_b30_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_0.r.l T4_5.r.r T5_5.l.r suffix3084 = some suffix3085 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_0.r.l T4_5.r.r T5_5.l.r ([2882487057390809094] ++ tail) = some tail from by
      intro tail
      rfl) suffix3085
  | decide +kernel

theorem ok_root_0_5_5_b30_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_0.r.r T4_5.r.l T5_5.l.l suffix3085 = some suffix3086 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_0.r.r T4_5.r.l T5_5.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3086
  | decide +kernel

theorem ok_root_0_5_5_b30_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_0.r.r T4_5.r.l T5_5.l.r suffix3086 = some suffix3087 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_0.r.r T4_5.r.l T5_5.l.r ([2549043473830942578] ++ tail) = some tail from by
      intro tail
      rfl) suffix3087
  | decide +kernel

theorem ok_root_0_5_5_b30_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_0.r.r T4_5.r.r T5_5.l.l suffix3087 = some suffix3088 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_0.r.r T4_5.r.r T5_5.l.l ([31849025039591770] ++ tail) = some tail from by
      intro tail
      rfl) suffix3088
  | decide +kernel

theorem ok_root_0_5_5_b30_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_0.r.r T4_5.r.r T5_5.l.r suffix3088 = some suffix3089 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_0.r.r T4_5.r.r T5_5.l.r ([2188757050001306406] ++ tail) = some tail from by
      intro tail
      rfl) suffix3089
  | decide +kernel

theorem ok_root_0_5_5_b30_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_0.r.l T4_5.r.l T5_5.l.l suffix3089 = some suffix3122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_0.r.l T4_5.r.l T5_5.l.l ([0, 6993812662111974, 249967508757237758, 7170357200260470, 7099679562313142, 6844278963515142, 312789350823915518, 7029550891986358, 6862116079963726, 13, 13, 9, 366543190622112918, 17, 420013450298355686, 6571999679598022, 105096672910200318, 7336671227236310, 709800914681573374, 7451711858863678, 7627183032639342, 7151944566657014, 718544342571888638, 7284508673248894, 7310446106488806, 13, 13, 6985373143412278, 285909075174575710, 13, 789871569209208830, 6835744963948174, 6421714814439422] ++ tail) = some tail from by
      intro tail
      rfl) suffix3122
  | decide +kernel

theorem ok_root_0_5_5_b30_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_0.r.l T4_5.r.l T5_5.l.r suffix3122 = some suffix3155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_0.r.l T4_5.r.l T5_5.l.r ([0, 2563, 2563, 2563, 2563, 2563, 2563, 2563, 2563, 13, 13, 2563, 2563, 2072443086515215542, 13, 2595, 2563, 2563, 2563, 2563, 2563, 2579, 2579, 2579, 2563, 13, 2591, 2591, 2563, 2334271988969565494, 13, 2591, 2563] ++ tail) = some tail from by
      intro tail
      rfl) suffix3155
  | decide +kernel

theorem ok_root_0_5_5_b30_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_0.r.l T4_5.r.r T5_5.l.l suffix3155 = some suffix3181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_0.r.l T4_5.r.r T5_5.l.l ([0, 7337946773564502, 7390835294223234, 7672980243495354, 7197097507245238, 7161964850859078, 7364566846647266, 7435236406114994, 231779091241970330, 6783578282765478, 6405355267148786, 6766690789829130, 7584160018136334, 7830519601798358, 62072374488472266, 7416922472787302, 7531263217720718, 7566834002656382, 7769444915305410, 7153057197567206, 160125962863713282, 124414658416703962, 7003386068446550, 6765823189658950, 7179728810249302, 7083281368357682] ++ tail) = some tail from by
      intro tail
      rfl) suffix3181
  | decide +kernel

theorem ok_root_0_5_5_b30_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_0.r.l T4_5.r.r T5_5.l.r suffix3181 = some suffix3214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_0.r.l T4_5.r.r T5_5.l.r ([0, 2563, 2563, 647506134105592882, 2822247739013758982, 2595, 2563, 2599, 2583, 2595, 2563, 1272164846306206390, 3010413469072449542, 2595, 2563, 2595, 2595, 2583, 2563, 1354614761299383946, 3336252055798083590, 2583, 2563, 2583, 2583, 2591, 2563, 1398775903756227486, 3416019013373100038, 2595, 2563, 2595, 2583] ++ tail) = some tail from by
      intro tail
      rfl) suffix3214
  | decide +kernel

theorem ok_root_0_5_5_b30_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_0.r.r T4_5.r.l T5_5.l.l suffix3214 = some suffix3242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_0.r.r T4_5.r.l T5_5.l.l ([0, 6694796812881686, 330592806058225662, 6888796123295206, 6642230716485286, 339389096422666238, 21, 6431201592299238, 17, 446890075459850238, 17, 5806314586885838, 17, 17, 5608470987124526, 718306993883942910, 7117374215458462, 70061842178371582, 1, 1, 123841274923896830, 17, 807692616637935614, 6677380829368006, 132293900082786302, 17, 17, 213130132110905342] ++ tail) = some tail from by
      intro tail
      rfl) suffix3242
  | decide +kernel

theorem ok_root_0_5_5_b30_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_0.r.r T4_5.r.l T5_5.l.r suffix3242 = some suffix3275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_0.r.r T4_5.r.l T5_5.l.r ([0, 1649689661145169654, 3644524809934338938, 2567, 2567, 1496193534057218046, 3482122870526573606, 2603, 2567, 1937071214706605494, 3598741343968426538, 1094379373474782662, 2567, 1801549809312530126, 3378047730566822562, 1157430137004531198, 3269803658509809850, 2037570974624911182, 3915360911643343950, 2579, 2579, 1947164884859850750, 4032014696675286430, 2603, 2579, 2234928914175729174, 3905487297876507442, 2595, 2595, 2153490286703501078, 3878122780981459970, 1495586750095409150, 3931920355911793218] ++ tail) = some tail from by
      intro tail
      rfl) suffix3275
  | decide +kernel

theorem ok_root_0_5_5_b30_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_0.r.r T4_5.r.r T5_5.l.l suffix3275 = some suffix3308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_0.r.r T4_5.r.r T5_5.l.l ([0, 7065095898680566, 6950772526353614, 7232530869972014, 7223975370541922, 21, 6748453621017910, 21, 7030392445471714, 6660355578957054, 6220533999889582, 6854221770583062, 6581792229960434, 17, 6035790075555118, 21, 6388174919986082, 7267320079895966, 7267302908317190, 7417197250030798, 7505407313288294, 7117777824902598, 7021012111085158, 7267612036984070, 7267835308068062, 6853775077223854, 6519420681391606, 7030083459296446, 6836792960764942, 6704215642353126, 6273112679124598, 6880481074769158, 6599203758902446] ++ tail) = some tail from by
      intro tail
      rfl) suffix3308
  | decide +kernel

theorem ok_root_0_5_5_b30_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_0.r.r T4_5.r.r T5_5.l.r suffix3308 = some suffix3341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_0.r.r T4_5.r.r T5_5.l.r ([0, 2587, 2567, 2587, 2571, 2587, 2567, 2587, 2571, 2595, 2567, 2595, 2595, 2595, 2567, 2587, 2587, 2595, 2579, 2587, 2583, 2587, 2579, 2587, 2587, 2595, 2595, 2595, 2595, 2595, 2595, 2587, 2587] ++ tail) = some tail from by
      intro tail
      rfl) suffix3341
  | decide +kernel

theorem ok_root_0_5_5_b30_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_0.r.l T4_5.r.l T5_5.l.l suffix3341 = some suffix3342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_0.r.l T4_5.r.l T5_5.l.l ([1946254586115550406] ++ tail) = some tail from by
      intro tail
      rfl) suffix3342
  | decide +kernel

theorem ok_root_0_5_5_b30_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_0.r.l T4_5.r.l T5_5.l.r suffix3342 = some suffix3368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_0.r.l T4_5.r.l T5_5.l.r ([0, 13, 13, 2197762188661430162, 3886612434336166670, 17, 13, 2035632425630316890, 3607389059594016058, 17, 13, 13, 2450086307572943178, 4607205507054695302, 13, 13, 2242797381432425282, 4201863767689745938, 13, 13, 2693158250248017826, 3931648481922815018, 17, 13, 17, 3733489900548822490] ++ tail) = some tail from by
      intro tail
      rfl) suffix3368
  | decide +kernel

theorem ok_root_0_5_5_b30_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_0.r.l T4_5.r.r T5_5.l.l suffix3368 = some suffix3375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_0.r.l T4_5.r.r T5_5.l.l ([0, 519010853138508474, 699651911977699978, 6457899745996118, 465218140102421506, 429515588798802410, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3375
  | decide +kernel

theorem ok_root_0_5_5_b30_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_0.r.l T4_5.r.r T5_5.l.r suffix3375 = some suffix3400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_0.r.l T4_5.r.r T5_5.l.r ([0, 1991063975620101242, 3661873374410338310, 3198834410298679302, 1738457415431525994, 3616397281319170406, 1621936644907524942, 3243434957035274246, 17, 3449764069244302006, 2591, 2591, 2063892254293484078, 3518695588354949126, 2595, 2595, 2595, 2595, 2621101601370997938, 4003707003866353886, 3626117754239164422, 2467978904500983466, 3760512323097531158, 2449965451169194878, 3805698712071581702] ++ tail) = some tail from by
      intro tail
      rfl) suffix3400
  | decide +kernel

theorem ok_root_0_5_5_b30_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_0.r.r T4_5.r.l T5_5.l.l suffix3400 = some suffix3401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_0.r.r T4_5.r.l T5_5.l.l ([1224984209402990270] ++ tail) = some tail from by
      intro tail
      rfl) suffix3401
  | decide +kernel

theorem ok_root_0_5_5_b30_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_0.r.r T4_5.r.l T5_5.l.r suffix3401 = some suffix3421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_0.r.r T4_5.r.l T5_5.l.r ([0, 17, 13, 1936553233492753010, 3386712634643232458, 17, 3215575925860956114, 17, 17, 13, 2125703902328765494, 3877604628576933818, 17, 17, 17, 3634410415934273722, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3421
  | decide +kernel

theorem ok_root_0_5_5_b30_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_0.r.r T4_5.r.r T5_5.l.l suffix3421 = some suffix3422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_0.r.r T4_5.r.r T5_5.l.l ([617026344750214090] ++ tail) = some tail from by
      intro tail
      rfl) suffix3422
  | decide +kernel

theorem ok_root_0_5_5_b30_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_0.r.r T4_5.r.r T5_5.l.r suffix3422 = some suffix3455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_0.r.r T4_5.r.r T5_5.l.r ([0, 1621302063104546874, 3350684696818873286, 1324232653233063162, 3314868028427243526, 1585273231323339098, 3152526252783129962, 1243000519039055578, 3161534362763719158, 17, 3287634319257359426, 17, 3368699817058767198, 17, 17, 17, 3215577257703076622, 2595, 2595, 2595, 2595, 2595, 2595, 2607, 2595, 17, 3571360966722909378, 2314857152758351234, 3670440957522989518, 17, 17, 17, 3490296791779619718] ++ tail) = some tail from by
      intro tail
      rfl) suffix3455
  | decide +kernel

theorem ok_root_0_5_5_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_0.r.v).add T4_5.r.v).add T5_5.l.v) T1_10.r T2_3.r T3_0.r T4_5.r T5_5.l suffix2879 = some suffix3455 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_10.r T2_3.r T3_0.r T4_5.r T5_5.l suffix2880 = some suffix3455
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix3089)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3082)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2972)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2935)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2902)
            · exact ok_root_0_5_5_b30_b0
            · exact ok_root_0_5_5_b30_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2944)
            · exact ok_root_0_5_5_b30_b2
            · exact ok_root_0_5_5_b30_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3021)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2994)
            · exact ok_root_0_5_5_b30_b4
            · exact ok_root_0_5_5_b30_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3049)
            · exact ok_root_0_5_5_b30_b6
            · exact ok_root_0_5_5_b30_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3085)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3084)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3083)
            · exact ok_root_0_5_5_b30_b8
            · exact ok_root_0_5_5_b30_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3084)
            · exact ok_root_0_5_5_b30_b10
            · exact ok_root_0_5_5_b30_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3087)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3086)
            · exact ok_root_0_5_5_b30_b12
            · exact ok_root_0_5_5_b30_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3088)
            · exact ok_root_0_5_5_b30_b14
            · exact ok_root_0_5_5_b30_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3341)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3214)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3155)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3122)
            · exact ok_root_0_5_5_b30_b16
            · exact ok_root_0_5_5_b30_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3181)
            · exact ok_root_0_5_5_b30_b18
            · exact ok_root_0_5_5_b30_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3275)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3242)
            · exact ok_root_0_5_5_b30_b20
            · exact ok_root_0_5_5_b30_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3308)
            · exact ok_root_0_5_5_b30_b22
            · exact ok_root_0_5_5_b30_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3400)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3368)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3342)
            · exact ok_root_0_5_5_b30_b24
            · exact ok_root_0_5_5_b30_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3375)
            · exact ok_root_0_5_5_b30_b26
            · exact ok_root_0_5_5_b30_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3421)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3401)
            · exact ok_root_0_5_5_b30_b28
            · exact ok_root_0_5_5_b30_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3422)
            · exact ok_root_0_5_5_b30_b30
            · exact ok_root_0_5_5_b30_b31

theorem ok_root_0_5_5_b31_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.r.l.v) T1_10.r.l T2_3.r.l T3_0.r.l T4_5.r.l T5_5.r.l suffix3456 = some suffix3481 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.r.l.v) T1_10.r.l T2_3.r.l T3_0.r.l T4_5.r.l T5_5.r.l ([0, 13, 13, 3987385448546881542, 4247955302877492250, 5, 4221194190710403078, 4500839862969487366, 1, 4130422883476303934, 4608687484219888630, 4608995909738640166, 4608961206914478102, 4609190162594750582, 4608423429312140602, 4608855086112076818, 4608661950421283182, 4609031729577128310, 13, 13, 4473057197914812422, 1, 13, 4607786705368322278, 4608459940979773702] ++ tail) = some tail from by
      intro tail
      rfl) suffix3481
  | decide +kernel

theorem ok_root_0_5_5_b31_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.r.r.v) T1_10.r.l T2_3.r.l T3_0.r.l T4_5.r.l T5_5.r.r suffix3481 = some suffix3482 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.r.r.v) T1_10.r.l T2_3.r.l T3_0.r.l T4_5.r.l T5_5.r.r ([4447341587213897734] ++ tail) = some tail from by
      intro tail
      rfl) suffix3482
  | decide +kernel

theorem ok_root_0_5_5_b31_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.r.l.v) T1_10.r.l T2_3.r.l T3_0.r.l T4_5.r.r T5_5.r.l suffix3482 = some suffix3493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.r.l.v) T1_10.r.l T2_3.r.l T3_0.r.l T4_5.r.r T5_5.r.l ([0, 3442714437808406534, 1, 3744719547088117766, 2611, 4240027501472800774, 3353073951925551110, 1, 3896926969055531014, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3493
  | decide +kernel

theorem ok_root_0_5_5_b31_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.r.r.v) T1_10.r.l T2_3.r.l T3_0.r.l T4_5.r.r T5_5.r.r suffix3493 = some suffix3493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.r.r.v) T1_10.r.l T2_3.r.l T3_0.r.l T4_5.r.r T5_5.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3493
  | decide +kernel

theorem ok_root_0_5_5_b31_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.r.l.v) T1_10.r.l T2_3.r.l T3_0.r.r T4_5.r.l T5_5.r.l suffix3493 = some suffix3505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.r.l.v) T1_10.r.l T2_3.r.l T3_0.r.r T4_5.r.l T5_5.r.l ([0, 3986800258649682422, 4608706316976517278, 5, 4428090413844264570, 5, 4608327629727019710, 4608864586328085094, 4220908256421213338, 4608679928160457526, 4265460313937146638, 4608288356784861686] ++ tail) = some tail from by
      intro tail
      rfl) suffix3505
  | decide +kernel

theorem ok_root_0_5_5_b31_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.r.r.v) T1_10.r.l T2_3.r.l T3_0.r.r T4_5.r.l T5_5.r.r suffix3505 = some suffix3506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.r.r.v) T1_10.r.l T2_3.r.l T3_0.r.r T4_5.r.l T5_5.r.r ([4600042310799978510] ++ tail) = some tail from by
      intro tail
      rfl) suffix3506
  | decide +kernel

theorem ok_root_0_5_5_b31_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.r.l.v) T1_10.r.l T2_3.r.l T3_0.r.r T4_5.r.r T5_5.r.l suffix3506 = some suffix3532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.r.l.v) T1_10.r.l T2_3.r.l T3_0.r.r T4_5.r.r T5_5.r.l ([0, 3510004566315012102, 3996648403675230214, 3046635637498830854, 3608714424837050374, 4167582956270342150, 3055440633703374854, 1, 3590422683964747782, 5, 3198975052350722054, 2567, 4465022790242758662, 3415957293670842374, 1, 2567, 4608926940361298038, 3510295545533808646, 4023837629327704070, 4103683498936225798, 4383412502217969670, 3491876162444828678, 4121363628379074806, 4608315449207894046, 3599654767270531078, 4005330465340862470] ++ tail) = some tail from by
      intro tail
      rfl) suffix3532
  | decide +kernel

theorem ok_root_0_5_5_b31_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.r.r.v) T1_10.r.l T2_3.r.l T3_0.r.r T4_5.r.r T5_5.r.r suffix3532 = some suffix3533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.r.r.v) T1_10.r.l T2_3.r.l T3_0.r.r T4_5.r.r T5_5.r.r ([3564426465677185030] ++ tail) = some tail from by
      intro tail
      rfl) suffix3533
  | decide +kernel

theorem ok_root_0_5_5_b31_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.r.l.v) T1_10.r.l T2_3.r.r T3_0.r.l T4_5.r.l T5_5.r.l suffix3533 = some suffix3534 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.r.l.v) T1_10.r.l T2_3.r.r T3_0.r.l T4_5.r.l T5_5.r.l ([4607566494652133510] ++ tail) = some tail from by
      intro tail
      rfl) suffix3534
  | decide +kernel

theorem ok_root_0_5_5_b31_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.r.r.v) T1_10.r.l T2_3.r.r T3_0.r.l T4_5.r.l T5_5.r.r suffix3534 = some suffix3534 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.l.v).add T5_5.r.r.v) T1_10.r.l T2_3.r.r T3_0.r.l T4_5.r.l T5_5.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3534
  | decide +kernel

theorem ok_root_0_5_5_b31_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.r.l.v) T1_10.r.l T2_3.r.r T3_0.r.l T4_5.r.r T5_5.r.l suffix3534 = some suffix3535 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.r.l.v) T1_10.r.l T2_3.r.r T3_0.r.l T4_5.r.r T5_5.r.l ([3536551244563619846] ++ tail) = some tail from by
      intro tail
      rfl) suffix3535
  | decide +kernel

theorem ok_root_0_5_5_b31_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.r.r.v) T1_10.r.l T2_3.r.r T3_0.r.l T4_5.r.r T5_5.r.r suffix3535 = some suffix3535 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_5.r.r.v).add T5_5.r.r.v) T1_10.r.l T2_3.r.r T3_0.r.l T4_5.r.r T5_5.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3535
  | decide +kernel

theorem ok_root_0_5_5_b31_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.r.l.v) T1_10.r.l T2_3.r.r T3_0.r.r T4_5.r.l T5_5.r.l suffix3535 = some suffix3536 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.r.l.v) T1_10.r.l T2_3.r.r T3_0.r.r T4_5.r.l T5_5.r.l ([4021782407144272590] ++ tail) = some tail from by
      intro tail
      rfl) suffix3536
  | decide +kernel

theorem ok_root_0_5_5_b31_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.r.r.v) T1_10.r.l T2_3.r.r T3_0.r.r T4_5.r.l T5_5.r.r suffix3536 = some suffix3536 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.l.v).add T5_5.r.r.v) T1_10.r.l T2_3.r.r T3_0.r.r T4_5.r.l T5_5.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3536
  | decide +kernel

theorem ok_root_0_5_5_b31_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.r.l.v) T1_10.r.l T2_3.r.r T3_0.r.r T4_5.r.r T5_5.r.l suffix3536 = some suffix3537 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_5.r.r.v).add T5_5.r.l.v) T1_10.r.l T2_3.r.r T3_0.r.r T4_5.r.r T5_5.r.l ([3459423144944979974] ++ tail) = some tail from by
      intro tail
      rfl) suffix3537
  | decide +kernel


end MUB6Joint.Seed0Native.Slab10_03
