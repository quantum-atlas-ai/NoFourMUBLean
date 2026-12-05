import MUB6Joint.FirstArithmetic.Parts.Slab09_07.Part000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab09_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_9_0_4_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_7.r T3_9.r T4_0.r T5_4.l suffix715 = some suffix1267 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_9.r T2_7.r T3_9.r T4_0.r T5_4.l suffix716 = some suffix1267
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix892)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix802)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix781)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix779)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix749)
            · exact ok_root_9_0_4_b30_b0
            · exact ok_root_9_0_4_b30_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix780)
            · exact ok_root_9_0_4_b30_b2
            · exact ok_root_9_0_4_b30_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix800)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix799)
            · exact ok_root_9_0_4_b30_b4
            · exact ok_root_9_0_4_b30_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix801)
            · exact ok_root_9_0_4_b30_b6
            · exact ok_root_9_0_4_b30_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix860)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix858)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix825)
            · exact ok_root_9_0_4_b30_b8
            · exact ok_root_9_0_4_b30_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix859)
            · exact ok_root_9_0_4_b30_b10
            · exact ok_root_9_0_4_b30_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix890)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix861)
            · exact ok_root_9_0_4_b30_b12
            · exact ok_root_9_0_4_b30_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix891)
            · exact ok_root_9_0_4_b30_b14
            · exact ok_root_9_0_4_b30_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1049)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix990)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix956)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix925)
            · exact ok_root_9_0_4_b30_b16
            · exact ok_root_9_0_4_b30_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix975)
            · exact ok_root_9_0_4_b30_b18
            · exact ok_root_9_0_4_b30_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1047)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1018)
            · exact ok_root_9_0_4_b30_b20
            · exact ok_root_9_0_4_b30_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1048)
            · exact ok_root_9_0_4_b30_b22
            · exact ok_root_9_0_4_b30_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1161)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1114)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1081)
            · exact ok_root_9_0_4_b30_b24
            · exact ok_root_9_0_4_b30_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1129)
            · exact ok_root_9_0_4_b30_b26
            · exact ok_root_9_0_4_b30_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1222)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1189)
            · exact ok_root_9_0_4_b30_b28
            · exact ok_root_9_0_4_b30_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1235)
            · exact ok_root_9_0_4_b30_b30
            · exact ok_root_9_0_4_b30_b31

theorem ok_root_9_0_4_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_7.r T3_9.r T4_0.r T5_4.r suffix1267 = some suffix1512 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_7.r T3_9.r T4_0.r T5_4.r ([0, 3270768086867001350, 1, 1, 3090118103479787574, 2586651461902839814, 0, 3787797693462463046, 1, 1, 3724615202665267958, 3670440237431505398, 3895628559735857486, 1, 21, 21, 21, 21, 4057749178336429226, 3904627014084453374, 4255907076350100486, 4048741815270134542, 3598928370636546302, 1, 1, 1, 3499681864088625622, 3481421406869725190, 3405299622400131078, 1, 4148129549627540150, 4183850740988739766, 4580518647225303046, 3887316637140144134, 4021843801589801894, 3895620124184830550, 4427043952401666438, 4012801288159686662, 3905146712967020550, 3582289545182932998, 3388459500007583774, 0, 3661432720449627038, 17, 3697461199507440302, 3895619471374738802, 3751504515009316050, 4030726940253857066, 3841576094913483842, 3751504180119160354, 3832568419110086178, 3404930152485134998, 3350684878687174934, 3404789105693192198, 3035837378359635974, 3287669247427765086, 3161533513806512742, 3125504072518103502, 3859590837715485850, 3661432745867428766, 3985690909545444270, 3697461052640817678, 3625403485142787482, 3458770599326500010, 3634409906523190626, 3350754052404147198, 3634411396658475446, 2947087972501025646, 2829889657406223214, 2649975403344732166, 1, 1, 2055201108420902918, 2235213349076889606, 1362719681759842310, 0, 3162651476637696006, 1, 1, 1, 3081269852373975126, 2838216329715490822, 2568620244183400454, 1, 2443, 2455, 2443, 4132090686930104326, 2443, 2455, 2443, 2455, 2514929687421444102, 1, 1, 1, 2325505738482089990, 2181460884229292038, 1677875710375231494, 1, 2443, 2455, 2443, 1, 2435, 2455, 2443, 2455, 0, 1, 1, 1, 1, 3198601099261632518, 1, 1, 3180146741738397702, 2919070007402270726, 2577662626515382318, 1, 1, 1, 1, 2514947269965799430, 1, 1, 2361516925075030022, 2208412120988692486, 1669000476927864838, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2451, 2110334501119849390, 1795697849351009890, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2443, 1318559160652002206, 1255745761870395058, 1, 2434805330077544574, 0, 2909921719783539014, 2738767581965762566, 2334107376341667846, 2172136350843342854, 2711551989428904494, 2594203638795833350, 2000572388097388798, 1937773007833395486, 2435, 2455, 2451, 2455, 2435, 3071461400874341118, 2447, 2307102682524939298, 2036958591547752454, 1956016951510376454, 1191363689370226694, 1290363763202633734, 1658343751236108438, 1622433838316818438, 700321504272838958, 997497601181872446, 2435, 2435, 2435, 2455, 2435, 2435, 2435, 2459, 0, 2558799612776419334, 1, 2423313289077829638, 5, 3125566795851083782, 2846554887913426950, 2361357585279349278, 2235353707178881622, 2873303343352525254, 17, 2181125398803248054, 5, 1893036916491743238, 1, 1631555412114731014, 1164078053618348366, 2126951400976068614, 2009928204801323014, 1488618632391946718, 1560579477963010574, 1793214296071393286, 1757361472012283950, 1362341594681832350, 1443336113686049622, 0, 1704737882402452142, 1, 1, 5, 1551536089674544266, 5, 2451, 1939047941297665314, 1651450539608635274, 1651318907509667498, 1821936149027878762, 1794835807308084826, 1534268851011713138, 836414533827293934, 1, 1, 1, 773170307211982034, 944148926603195426, 809515582582945410, 5, 2443, 1210230568009069874, 1089033204662212530, 1151907892434040506, 2451, 1124486012869801586, 980841088782694546, 1061730192260593562, 1777094662968833090] ++ tail) = some tail from by
      intro tail
      rfl) suffix1512
  | decide +kernel

theorem ok_root_9_0_4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_7.v).add T3_9.v).add T4_0.v).add T5_4.v) T1_9 T2_7 T3_9 T4_0 T5_4 suffix235 = some suffix1512 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_9 T2_7 T3_9 T4_0 T5_4 suffix236 = some suffix1512
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix290)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix241)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix239)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix238)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix237)
            · exact ok_root_9_0_4_b0
            · exact ok_root_9_0_4_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix239)
            · exact ok_root_9_0_4_b2
            · exact ok_root_9_0_4_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix240)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix240)
            · exact ok_root_9_0_4_b4
            · exact ok_root_9_0_4_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix241)
            · exact ok_root_9_0_4_b6
            · exact ok_root_9_0_4_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix263)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix252)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix251)
            · exact ok_root_9_0_4_b8
            · exact ok_root_9_0_4_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix260)
            · exact ok_root_9_0_4_b10
            · exact ok_root_9_0_4_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix277)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix276)
            · exact ok_root_9_0_4_b12
            · exact ok_root_9_0_4_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix289)
            · exact ok_root_9_0_4_b14
            · exact ok_root_9_0_4_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix339)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix310)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix302)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix301)
            · exact ok_root_9_0_4_b16
            · exact ok_root_9_0_4_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix309)
            · exact ok_root_9_0_4_b18
            · exact ok_root_9_0_4_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix321)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix320)
            · exact ok_root_9_0_4_b20
            · exact ok_root_9_0_4_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix338)
            · exact ok_root_9_0_4_b22
            · exact ok_root_9_0_4_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix476)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix377)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix366)
            · exact ok_root_9_0_4_b24
            · exact ok_root_9_0_4_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix450)
            · exact ok_root_9_0_4_b26
            · exact ok_root_9_0_4_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix715)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix605)
            · exact ok_root_9_0_4_b28
            · exact ok_root_9_0_4_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1267)
            · exact ok_root_9_0_4_b30
            · exact ok_root_9_0_4_b31

theorem ok_root_9_0_5 : run_root_9_0 T5_5 suffix1512 = some suffix1522 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_5 ([0, 4301121416010473478, 3654067287271120902, 0, 3634447976919171078, 3053448066920817342, 0, 3054728090333065222, 2531795889228345582, 1902940649129243730] ++ tail) = some tail from by
      intro tail
      rfl) suffix1522
  | decide +kernel

theorem ok_root_9_0_6 : run_root_9_0 T5_6 suffix1522 = some suffix1522 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1522
  | decide +kernel

theorem ok_root_9_0_7 : run_root_9_0 T5_7 suffix1522 = some suffix1522 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1522
  | decide +kernel

theorem ok_root_9_0_8 : run_root_9_0 T5_8 suffix1522 = some suffix1522 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1522
  | decide +kernel

theorem ok_root_9_0_9 : run_root_9_0 T5_9 suffix1522 = some suffix1522 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1522
  | decide +kernel

theorem ok_root_9_0_10 : run_root_9_0 T5_10 suffix1522 = some suffix1522 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1522
  | decide +kernel

theorem ok_root_9_0_11 : run_root_9_0 T5_11 suffix1522 = some suffix1522 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1522
  | decide +kernel

theorem ok_root_9_0 : run_root_9 T4_0 suffix124 = some suffix1522 := by
  have h12 : allH [] run_root_9_0 suffix1522 = some suffix1522 := rfl
  have h11 := prepend (f := run_root_9_0) ok_root_9_0_11 h12
  have h10 := prepend (f := run_root_9_0) ok_root_9_0_10 h11
  have h9 := prepend (f := run_root_9_0) ok_root_9_0_9 h10
  have h8 := prepend (f := run_root_9_0) ok_root_9_0_8 h9
  have h7 := prepend (f := run_root_9_0) ok_root_9_0_7 h8
  have h6 := prepend (f := run_root_9_0) ok_root_9_0_6 h7
  have h5 := prepend (f := run_root_9_0) ok_root_9_0_5 h6
  have h4 := prepend (f := run_root_9_0) ok_root_9_0_4 h5
  have h3 := prepend (f := run_root_9_0) ok_root_9_0_3 h4
  have h2 := prepend (f := run_root_9_0) ok_root_9_0_2 h3
  have h1 := prepend (f := run_root_9_0) ok_root_9_0_1 h2
  have h0 := prepend (f := run_root_9_0) ok_root_9_0_0 h1
  exact h0

theorem ok_root_9_1 : run_root_9 T4_1 suffix1522 = some suffix1559 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([2416928875672603138, 0, 3092118269748576302, 2516018904582864934, 1408229500438766286, 3156043390455321054, 2192140320829965810, 0, 3664233214100832262, 3164077812817671178, 3591656752623382622, 1, 1615360542458454022, 0, 1, 0, 2641968713014468614, 1, 2867588127206142798, 2254861023150339794, 1346080712900280326, 1, 8809990106059710, 710756865255928670, 1814946481223857618, 1715709899075220578, 1098557257408002354, 1201815649165244402, 0, 1, 2227638081106736650, 1, 1, 1390633264594548490, 1534524555891045986, 0, 2443935399328871070] ++ tail) = some tail from by
      intro tail
      rfl) suffix1559
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix1559 = some suffix1559 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1559
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix1559 = some suffix1559 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1559
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix1559 = some suffix1559 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1559
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix1559 = some suffix1559 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1559
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix1559 = some suffix1559 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1559
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix1559 = some suffix1559 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1559
  | decide +kernel

theorem ok_root_9_8 : run_root_9 T4_8 suffix1559 = some suffix1559 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1559
  | decide +kernel

theorem ok_root_9_9 : run_root_9 T4_9 suffix1559 = some suffix1559 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1559
  | decide +kernel

theorem ok_root_9_10 : run_root_9 T4_10 suffix1559 = some suffix1559 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1559
  | decide +kernel

theorem ok_root_9_11 : run_root_9 T4_11 suffix1559 = some suffix1581 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_11 ([0, 0, 9, 3379258729228673822, 9, 3654004419898971346, 3073577162218386278, 9, 3352852995103528370, 2965120905757677362, 0, 3797368212037247254, 4094368146902733630, 17, 3850584170910180802, 3518835700240760990, 2901354290819261254, 4023027829582123846, 4607216520786547014, 3450353589166937666, 3589376190933558706, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1581
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix124 = some suffix1581 := by
  have h12 : allH [] run_root_9 suffix1581 = some suffix1581 := rfl
  have h11 := prepend (f := run_root_9) ok_root_9_11 h12
  have h10 := prepend (f := run_root_9) ok_root_9_10 h11
  have h9 := prepend (f := run_root_9) ok_root_9_9 h10
  have h8 := prepend (f := run_root_9) ok_root_9_8 h9
  have h7 := prepend (f := run_root_9) ok_root_9_7 h8
  have h6 := prepend (f := run_root_9) ok_root_9_6 h7
  have h5 := prepend (f := run_root_9) ok_root_9_5 h6
  have h4 := prepend (f := run_root_9) ok_root_9_4 h5
  have h3 := prepend (f := run_root_9) ok_root_9_3 h4
  have h2 := prepend (f := run_root_9) ok_root_9_2 h3
  have h1 := prepend (f := run_root_9) ok_root_9_1 h2
  have h0 := prepend (f := run_root_9) ok_root_9_0 h1
  exact h0

theorem ok_root_10 : run_root T3_10 suffix1581 = some suffix1706 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([1975514540218747058, 0, 9, 9, 1929731889876731834, 1912033746989377330, 0, 3270076172324751002, 3054769075229484506, 3643417466974082178, 1577898051708740794, 1371260054042559398, 0, 9, 3098834138310870842, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 17, 17, 0, 9, 17, 3188625171277612578, 17, 9, 2090126202301325910, 9, 17, 2576567034240042506, 2477215447022543970, 9, 2431950820572013898, 0, 9, 2432873345665483922, 13, 2901000329680840482, 2325748575007963130, 9, 1042004811704804514, 7416033978685090, 7319976188646530, 1506287593830861218, 0, 9, 9, 9, 1793212320889959562, 9, 3107717844371261370, 13, 2423890983037794618, 9, 9, 9, 249916710910424330, 9, 190603334266063766, 853854348767272262, 6759981835221530, 9, 673376936168258282, 908372533704661634, 512109040281581970, 0, 3080467556511044970, 3044439527578358986, 2325511818576918194, 987487168319869302, 0, 2486169448813134638, 2368900262941659502, 1775488871404925846, 2981388738487977458, 2801245173981647994, 2207877517946124034, 2099928088807732666, 1243765994266259918, 1162666351265607686, 673185119036503014, 907319737648673590, 2435, 1441361118378324534, 2447, 1141620725812032986, 1162084091483174642, 1288484608924447986, 907432892496345226, 1060458952224929554, 1532066325306799274, 0, 1677741667332913258, 709996535231804978, 926362315471714458, 1034281890074326890, 908669008213965122, 854181430228416858, 1236539279086188274, 0, 0, 0, 0, 1007904723945822002, 0, 1007730376145107186, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1706
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix1706 = some suffix1706 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1706
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_9.v).add T2_7.v) T1_9 T2_7 L3 L4 L5 suffix0 = some suffix1706 := by
  have h12 : allH [] run_root suffix1706 = some suffix1706 := rfl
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


end MUB6Joint.Seed0Native.Slab09_07
