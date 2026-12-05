import MUB6Joint.FirstArithmetic.Parts.Slab08_00.Part005

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab08_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_8_6_8_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_8.l.v).add T4_6.r.v).add T5_8.r.v) T1_8.r T2_0.r T3_8.l T4_6.r T5_8.r suffix5344 = some suffix5700 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_8.r T2_0.r T3_8.l T4_6.r T5_8.r suffix5345 = some suffix5700
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix5468)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix5386)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5368)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5366)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5365)
            · exact ok_root_8_6_8_b27_b0
            · exact ok_root_8_6_8_b27_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5367)
            · exact ok_root_8_6_8_b27_b2
            · exact ok_root_8_6_8_b27_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5384)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5383)
            · exact ok_root_8_6_8_b27_b4
            · exact ok_root_8_6_8_b27_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5385)
            · exact ok_root_8_6_8_b27_b6
            · exact ok_root_8_6_8_b27_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5415)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5413)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5412)
            · exact ok_root_8_6_8_b27_b8
            · exact ok_root_8_6_8_b27_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5414)
            · exact ok_root_8_6_8_b27_b10
            · exact ok_root_8_6_8_b27_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5442)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5441)
            · exact ok_root_8_6_8_b27_b12
            · exact ok_root_8_6_8_b27_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5467)
            · exact ok_root_8_6_8_b27_b14
            · exact ok_root_8_6_8_b27_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix5538)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5487)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5477)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5476)
            · exact ok_root_8_6_8_b27_b16
            · exact ok_root_8_6_8_b27_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5486)
            · exact ok_root_8_6_8_b27_b18
            · exact ok_root_8_6_8_b27_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5516)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5515)
            · exact ok_root_8_6_8_b27_b20
            · exact ok_root_8_6_8_b27_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5537)
            · exact ok_root_8_6_8_b27_b22
            · exact ok_root_8_6_8_b27_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5589)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5564)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5563)
            · exact ok_root_8_6_8_b27_b24
            · exact ok_root_8_6_8_b27_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5588)
            · exact ok_root_8_6_8_b27_b26
            · exact ok_root_8_6_8_b27_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5643)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5622)
            · exact ok_root_8_6_8_b27_b28
            · exact ok_root_8_6_8_b27_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5676)
            · exact ok_root_8_6_8_b27_b30
            · exact ok_root_8_6_8_b27_b31

theorem ok_root_8_6_8_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_8.r.v).add T4_6.l.v).add T5_8.l.v) T1_8.r T2_0.r T3_8.r T4_6.l T5_8.l suffix5700 = some suffix5711 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_8.r.v).add T4_6.l.v).add T5_8.l.v) T1_8.r T2_0.r T3_8.r T4_6.l T5_8.l ([0, 17, 3282248923659626058, 3665732191953437254, 3970758706893366306, 4611558849636647454, 3818062929579369778, 3863028557083264810, 4070714557169639430, 4313934110379843590, 4430921915377968134] ++ tail) = some tail from by
      intro tail
      rfl) suffix5711
  | decide +kernel

theorem ok_root_8_6_8_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_8.r.v).add T4_6.l.v).add T5_8.r.v) T1_8.r T2_0.r T3_8.r T4_6.l T5_8.r suffix5711 = some suffix5717 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_8.r.v).add T4_6.l.v).add T5_8.r.v) T1_8.r T2_0.r T3_8.r T4_6.l T5_8.r ([0, 3065865036068095418, 3254492852086605642, 3547429138608890970, 13, 3637545111352526498] ++ tail) = some tail from by
      intro tail
      rfl) suffix5717
  | decide +kernel

theorem ok_root_8_6_8_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_8.r.v).add T4_6.r.v).add T5_8.l.v) T1_8.r T2_0.r T3_8.r T4_6.r T5_8.l suffix5717 = some suffix5838 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_8.r.v).add T4_6.r.v).add T5_8.l.v) T1_8.r T2_0.r T3_8.r T4_6.r T5_8.l ([0, 17, 2445450360309925994, 17, 17, 17, 2382400859734680986, 17, 3400214772499695098, 0, 17, 3011857023687190938, 17, 2066875157391305974, 17, 3210288086585845730, 17, 2085162535972686602, 17, 17, 17, 3692173245234612474, 3308817521668966834, 9, 2255832826638134838, 17, 3300003836661639634, 17, 2634135196007714014, 4260101787813487978, 3628779803834181482, 2499494658290092458, 2023, 17, 3538892529357260866, 17, 2760693382763031426, 17, 0, 17, 17, 17, 17, 17, 17, 9, 9, 495358240614403870, 9, 9, 17, 17, 17, 17, 3656654621694191970, 17, 3310143494119776878, 0, 17, 3566512262436144394, 17, 2211263910333483066, 17, 17, 17, 17, 3873092410083250342, 3927134862876152150, 17, 2418430039281939810, 17, 17, 17, 17, 4611576666481025230, 2023, 2814747684812489858, 2023, 17, 3953549151045109186, 17, 2886803553288104090, 4052506791480643590, 4304681239640711174, 2931841366927872582, 2023, 17, 4611584939577184686, 17, 3075955318195803538, 1977078794217957026, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 1098876780931090938, 2023, 17, 8469349960060190, 17, 17, 17, 1382603910501963482, 2031, 17, 8698413982939970, 17, 17, 17, 17, 3792027104075265674, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5838
  | decide +kernel

theorem ok_root_8_6_8_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_8.r.v).add T4_6.r.v).add T5_8.r.v) T1_8.r T2_0.r T3_8.r T4_6.r T5_8.r suffix5838 = some suffix5991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_8.r.v).add T4_6.r.v).add T5_8.r.v) T1_8.r T2_0.r T3_8.r T4_6.r T5_8.r ([0, 2147368205900138906, 306241018496445662, 1976882331773421482, 1885886749417285970, 216169829878745834, 8510940364213342, 0, 2048262625038855334, 2975665499509221570, 2012576876024851370, 2012040314594020282, 2408849662851943226, 3056264099192891938, 2174051152653397390, 2146607342948420894, 2516496248486702206, 3272524842597394578, 3047045794250778954, 2183344225287572566, 2137714493229927494, 3272779929336596722, 2579792934192933778, 2489250350987807634, 2299632974128040514, 0, 702197067545980926, 423334779968974646, 377990353822937086, 8415508581715638, 21, 17, 881769769889263614, 422833818478079998, 557395973352763390, 8064016532647702, 7804145543647078, 1161924774652301230, 1183976116460031974, 251864716809285630, 242319174782820038, 3020780659999533570, 1914007856464670222, 0, 3210112165354383050, 2984531961736865770, 2058140681449646522, 2021364173666888306, 3255209734153209770, 2508342271486929386, 2417689736884374098, 3620370740736525214, 3264005827825591738, 2274314151395079826, 2138994326411307034, 3575308355856479626, 13, 2670630592001464242, 2571207948928837826, 2023, 3290310543300544386, 2023, 2023, 3547684224970344242, 13, 2769348739315861978, 2597543450624608866, 4349434910823997774, 3718319634317870226, 2023, 2027, 4016370848139330658, 3601542703082055218, 3066947273101170378, 2850114466276026450, 0, 13, 13, 2093237050342582602, 13, 13, 2164472208899590938, 13, 13, 3353167424557213314, 13, 2027, 2245299508267723258, 13, 2669394337071958346, 13, 0, 585464895463836838, 225176165300203134, 8521345568050542, 21, 17, 1175435343119625606, 17, 54040113488154422, 855681354745805298, 522414346900368266, 8723948192644102, 8442103991676046, 17, 1346572644833385306, 17, 261206074765204822, 2023, 2027, 8134703561149846, 7857231737499150, 1274515324390501646, 1008802027471114014, 18012131695152950, 8661395492810678, 2027, 2027, 8310960898288626, 7985101922806934, 1499695834744003130, 2027, 252199690916691150, 8864092698840598, 0, 215798954864996198, 21, 1283037717308616070, 117089534639197582, 350660653785935350, 21, 21, 1166427921230949566, 8986379636805270, 233026471896805374, 466747090524971006, 21, 21, 1255708255903190638, 13, 89373881510449150, 2027, 52679808310177638, 7707630040468790, 21, 1134603647785110910, 1372529168018820382, 8520529901792966, 8212164353322878, 3237318480543443090, 2804256035020278186, 1796932709718731790, 1490027378365877614] ++ tail) = some tail from by
      intro tail
      rfl) suffix5991
  | decide +kernel

theorem ok_root_8_6_8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_8.v).add T2_0.v).add T3_8.v).add T4_6.v).add T5_8.v) T1_8 T2_0 T3_8 T4_6 T5_8 suffix4728 = some suffix5991 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_8 T2_0 T3_8 T4_6 T5_8 suffix4729 = some suffix5991
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix4782)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4746)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4746)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4736)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4736)
            · exact ok_root_8_6_8_b0
            · exact ok_root_8_6_8_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4745)
            · exact ok_root_8_6_8_b2
            · exact ok_root_8_6_8_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4746)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4746)
            · exact ok_root_8_6_8_b4
            · exact ok_root_8_6_8_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4746)
            · exact ok_root_8_6_8_b6
            · exact ok_root_8_6_8_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4781)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4755)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4754)
            · exact ok_root_8_6_8_b8
            · exact ok_root_8_6_8_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4773)
            · exact ok_root_8_6_8_b10
            · exact ok_root_8_6_8_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4781)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4781)
            · exact ok_root_8_6_8_b12
            · exact ok_root_8_6_8_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4782)
            · exact ok_root_8_6_8_b14
            · exact ok_root_8_6_8_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4827)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4819)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4796)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4795)
            · exact ok_root_8_6_8_b16
            · exact ok_root_8_6_8_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4813)
            · exact ok_root_8_6_8_b18
            · exact ok_root_8_6_8_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4820)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4820)
            · exact ok_root_8_6_8_b20
            · exact ok_root_8_6_8_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4826)
            · exact ok_root_8_6_8_b22
            · exact ok_root_8_6_8_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5700)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4860)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4850)
            · exact ok_root_8_6_8_b24
            · exact ok_root_8_6_8_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5344)
            · exact ok_root_8_6_8_b26
            · exact ok_root_8_6_8_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5717)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5711)
            · exact ok_root_8_6_8_b28
            · exact ok_root_8_6_8_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5838)
            · exact ok_root_8_6_8_b30
            · exact ok_root_8_6_8_b31

theorem ok_root_8_6_9 : run_root_8_6 T5_9 suffix5991 = some suffix5996 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_9 ([0, 0, 21, 0, 7344916957793854] ++ tail) = some tail from by
      intro tail
      rfl) suffix5996
  | decide +kernel

theorem ok_root_8_6_10 : run_root_8_6 T5_10 suffix5996 = some suffix5996 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5996
  | decide +kernel

theorem ok_root_8_6_11 : run_root_8_6 T5_11 suffix5996 = some suffix5996 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5996
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix4699 = some suffix5996 := by
  have h12 : allH [] run_root_8_6 suffix5996 = some suffix5996 := rfl
  have h11 := prepend (f := run_root_8_6) ok_root_8_6_11 h12
  have h10 := prepend (f := run_root_8_6) ok_root_8_6_10 h11
  have h9 := prepend (f := run_root_8_6) ok_root_8_6_9 h10
  have h8 := prepend (f := run_root_8_6) ok_root_8_6_8 h9
  have h7 := prepend (f := run_root_8_6) ok_root_8_6_7 h8
  have h6 := prepend (f := run_root_8_6) ok_root_8_6_6 h7
  have h5 := prepend (f := run_root_8_6) ok_root_8_6_5 h6
  have h4 := prepend (f := run_root_8_6) ok_root_8_6_4 h5
  have h3 := prepend (f := run_root_8_6) ok_root_8_6_3 h4
  have h2 := prepend (f := run_root_8_6) ok_root_8_6_2 h3
  have h1 := prepend (f := run_root_8_6) ok_root_8_6_1 h2
  have h0 := prepend (f := run_root_8_6) ok_root_8_6_0 h1
  exact h0

theorem ok_root_8_7 : run_root_8 T4_7 suffix5996 = some suffix6029 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([0, 765610502878783074, 0, 8363264877177018, 8231504364972122, 21, 8882259435063458, 8151926968150298, 368683836761287494, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 7576453157833314, 21, 0, 8900160262294758, 8768627831851810, 0, 8204901596777306, 8195975565036734, 8090818205961098, 7646212201131002, 171134742762077694, 0, 21, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix6029
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix6029 = some suffix6029 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6029
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix6029 = some suffix6029 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6029
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix6029 = some suffix6029 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6029
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix6029 = some suffix6029 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6029
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix4693 = some suffix6029 := by
  have h12 : allH [] run_root_8 suffix6029 = some suffix6029 := rfl
  have h11 := prepend (f := run_root_8) ok_root_8_11 h12
  have h10 := prepend (f := run_root_8) ok_root_8_10 h11
  have h9 := prepend (f := run_root_8) ok_root_8_9 h10
  have h8 := prepend (f := run_root_8) ok_root_8_8 h9
  have h7 := prepend (f := run_root_8) ok_root_8_7 h8
  have h6 := prepend (f := run_root_8) ok_root_8_6 h7
  have h5 := prepend (f := run_root_8) ok_root_8_5 h6
  have h4 := prepend (f := run_root_8) ok_root_8_4 h5
  have h3 := prepend (f := run_root_8) ok_root_8_3 h4
  have h2 := prepend (f := run_root_8) ok_root_8_2 h3
  have h1 := prepend (f := run_root_8) ok_root_8_1 h2
  have h0 := prepend (f := run_root_8) ok_root_8_0 h1
  exact h0

theorem ok_root_9 : run_root T3_9 suffix6029 = some suffix6036 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 0, 4610671148504824674, 3574406755093064750, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix6036
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix6036 = some suffix6039 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([0, 1408640734974238534, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix6039
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix6039 = some suffix6048 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([1035383718495415098, 1795876329076443922, 477218839770098990, 1508024184773119342, 13, 1237755430480817558, 2507265505493434366, 1035087685402640382, 2183034879021042838] ++ tail) = some tail from by
      intro tail
      rfl) suffix6048
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_8.v).add T2_0.v) T1_8 T2_0 L3 L4 L5 suffix0 = some suffix6048 := by
  have h12 : allH [] run_root suffix6048 = some suffix6048 := rfl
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


end MUB6Joint.Seed0Native.Slab08_00
