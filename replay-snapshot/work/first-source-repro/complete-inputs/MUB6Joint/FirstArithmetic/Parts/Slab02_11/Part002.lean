import MUB6Joint.FirstArithmetic.Parts.Slab02_11.Part001

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab02_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_2_4_11_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_11.l.v) T1_2.r T2_11.r T3_2.l T4_4.l T5_11.l suffix1823 = some suffix1832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_11.l.v) T1_2.r T2_11.r T3_2.l T4_4.l T5_11.l ([0, 21, 21, 21, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1832
  | decide +kernel

theorem ok_root_2_4_11_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_11.r.v) T1_2.r T2_11.r T3_2.l T4_4.l T5_11.r suffix1832 = some suffix1834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_11.r.v) T1_2.r T2_11.r T3_2.l T4_4.l T5_11.r ([0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1834
  | decide +kernel

theorem ok_root_2_4_11_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_11.l.v) T1_2.r T2_11.r T3_2.l T4_4.r T5_11.l suffix1834 = some suffix1928 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_11.l.v) T1_2.r T2_11.r T3_2.l T4_4.r T5_11.l ([0, 8318159290117126, 8485327738612974, 540428232595381170, 837665970899905646, 8071418133658586, 8150591334182110, 13, 990506050588417054, 13, 8959247742447302, 13, 13, 13, 13, 13, 8265881258183354, 8441897389542290, 17, 17, 8019290408765994, 0, 21, 21, 8239157845888086, 8415302691949966, 21, 21, 7530321443667006, 7662515897773454, 21, 21, 21, 8221479894158926, 21, 21, 13, 13, 21, 21, 17, 17, 21, 21, 21, 7865779854723930, 21, 21, 17, 17, 21, 21, 21, 21, 459363380242683986, 0, 17, 17, 17, 17, 1381738676491958674, 1210971325996563402, 17, 2832293579613050930, 17, 17, 17, 17, 13, 13, 13, 13, 17, 17, 17, 17, 810644799331010834, 17, 17, 17, 17, 17, 17, 324255434655419274, 17, 17, 8608216323755010, 8836991866825990, 17, 17, 8273625897913218, 8370460087676022, 13, 1080736373866154826] ++ tail) = some tail from by
      intro tail
      rfl) suffix1928
  | decide +kernel

theorem ok_root_2_4_11_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_11.r.v) T1_2.r T2_11.r T3_2.l T4_4.r T5_11.r suffix1928 = some suffix2029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_11.r.v) T1_2.r T2_11.r T3_2.l T4_4.r T5_11.r ([0, 8775624154271318, 1220472084911009062, 8326469892460126, 278700785316319230, 1274355971940855166, 1742879866156019470, 13, 13, 8732305579052238, 17, 17, 0, 21, 21, 8679408422063822, 54041083039256566, 21, 21, 7882666936766166, 44215177836457982, 8468002074300262, 161784143633633278, 21, 7688912883601246, 134014285928771582, 21, 21, 8715340616879302, 27020224574938598, 21, 21, 8037526696201350, 8301632464031158, 21, 8495189627665766, 8768074358988398, 21, 21, 7830586976062774, 8055101794111022, 8600123766001286, 0, 17, 17, 17, 17, 1089866828201561662, 1319551027353325286, 2868727013419571714, 2760421372871600874, 17, 17, 17, 17, 13, 1125614408385540094, 13, 13, 17, 17, 17, 17, 945753174254062298, 1134904684655799302, 17, 17, 17, 17, 17, 17, 504399930339085582, 756601938531913198, 17, 17, 0, 17, 17, 1562684336956632790, 1787759125985807966, 2706264261925178210, 2688188591411973026, 1337363262221234174, 2616525863782477158, 2607404804944391502, 17, 17, 1337566908136860854, 1553739861847768334, 17, 17, 17, 17, 1017811051590983246, 1265509262785289822, 17, 17, 17, 8581609110072790, 1355579190591327382, 1850975372579081638] ++ tail) = some tail from by
      intro tail
      rfl) suffix2029
  | decide +kernel

theorem ok_root_2_4_11_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_11.l.v) T1_2.r T2_11.r T3_2.r T4_4.l T5_11.l suffix2029 = some suffix2031 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_11.l.v) T1_2.r T2_11.r T3_2.r T4_4.l T5_11.l ([0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2031
  | decide +kernel

theorem ok_root_2_4_11_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_11.r.v) T1_2.r T2_11.r T3_2.r T4_4.l T5_11.r suffix2031 = some suffix2035 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_11.r.v) T1_2.r T2_11.r T3_2.r T4_4.l T5_11.r ([0, 21, 7048061039742118, 6071506281360718] ++ tail) = some tail from by
      intro tail
      rfl) suffix2035
  | decide +kernel

theorem ok_root_2_4_11_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_11.l.v) T1_2.r T2_11.r T3_2.r T4_4.r T5_11.l suffix2035 = some suffix2088 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_11.l.v) T1_2.r T2_11.r T3_2.r T4_4.r T5_11.l ([0, 7696777079094590, 13, 7724183726311818, 0, 21, 21, 13, 6711641034554814, 13, 13, 13, 13, 21, 21, 21, 7091080141581090, 21, 21, 6043517092068082, 21, 21, 21, 13, 1053187011067074194, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 1183232848639440330, 908772755761428514, 2939904983211446998, 2931100093668201578, 13, 1704462933061982026, 3029022599967970466, 13, 782254152216357490, 13, 13, 13, 13, 6799774514182730, 2101333853891360506, 7921353066327110, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2088
  | decide +kernel

theorem ok_root_2_4_11_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_11.r.v) T1_2.r T2_11.r T3_2.r T4_4.r T5_11.r suffix2088 = some suffix2342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_11.r.v) T1_2.r T2_11.r T3_2.r T4_4.r T5_11.r ([0, 7705401062965070, 611091251393892350, 1921752817340476314, 2228032775979265214, 13, 13, 13, 13, 13, 13, 13, 0, 21, 21, 6905455325667102, 142304066941964286, 21, 21, 537247777227038214, 330249379958530046, 21, 21, 13, 178200837127344126, 13, 13, 21, 21, 683, 703, 21, 21, 6140591581740142, 703, 21, 21, 7099979283852582, 7302529647545886, 21, 6219747920907590, 6413532239556166, 0, 1, 448848290589675518, 701358016068136958, 6255545504198502, 600923277878038526, 808537830378131454, 412661052721893374, 13, 7180165752229286, 7461786514206302, 703, 80279949835894782, 6493718796176838, 6784152822656630, 703, 671, 21, 7593023736393494, 43987072994598910, 21, 6695264569937726, 61116940824309758, 0, 1678206593775565802, 1606527231158517238, 13, 2948789035624168050, 13, 2019697313537506298, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 707, 703, 2958499922828121682, 707, 703, 703, 3056140954428134922, 703, 431347214919904550, 1251301414225116686, 2489615388898920626, 2481065585918896826, 13, 703, 13, 13, 0, 1580029120495710206, 1751395162772369406, 3030302428989623318, 2913200652444650574, 1983967583219694998, 1966436969217945446, 3029154539978816186, 3092583166220667910, 1399506904268828670, 1543886447216381950, 13, 2742195198340935230, 13, 13, 13, 13, 703, 1319552037063544566, 711, 2805704265339341666, 703, 671, 703, 711, 666089544643538942, 981482723737468926, 2481479267970190494, 2472472661135281470, 703, 711, 707, 711, 0, 13, 13, 13, 13, 21, 21, 680664157916871490, 356290661306555726, 1315056064688413490, 13, 13, 0, 14237446538641406, 185862677102006270, 933032380694413182, 1005613676770779134, 13, 13, 13, 13, 5582920050191894, 5895361463905990, 5089132366938062, 321049706377981950, 17, 4641437961146198, 1179948170230545542, 932250173469597326, 5537904867315630, 168147243057197054, 13, 410114014638436310, 0, 13, 13, 13, 13, 13, 13, 13, 13, 2090848911424755770, 2018782521092331994, 13, 3181414911527335698, 13, 13, 13, 13, 13, 13, 13, 13, 0, 13, 2262601422186249550, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 703, 671, 703, 679, 2396280047456213570, 2360409579796847586, 3324826412388022226, 3370038330169678082, 1460608846206586174, 1298822306900586350, 13, 711, 13, 13, 13, 13, 7974155284860350, 26173202893533182, 1768898711685114642, 0, 13, 13, 13, 13, 13, 13, 746714387885223934, 972088316638576638, 13, 2265306589152964374, 13, 971159706768273406, 13, 13, 13, 13, 13, 592346504134709038, 13, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2342
  | decide +kernel

theorem ok_root_2_4_11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_2.v).add T2_11.v).add T3_2.v).add T4_4.v).add T5_11.v) T1_2 T2_11 T3_2 T4_4 T5_11 suffix575 = some suffix2342 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_2 T2_11 T3_2 T4_4 T5_11 suffix576 = some suffix2342
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix608)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix603)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix599)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix590)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix588)
            · exact ok_root_2_4_11_b0
            · exact ok_root_2_4_11_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix598)
            · exact ok_root_2_4_11_b2
            · exact ok_root_2_4_11_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix601)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix600)
            · exact ok_root_2_4_11_b4
            · exact ok_root_2_4_11_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix602)
            · exact ok_root_2_4_11_b6
            · exact ok_root_2_4_11_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix606)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix604)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix604)
            · exact ok_root_2_4_11_b8
            · exact ok_root_2_4_11_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix605)
            · exact ok_root_2_4_11_b10
            · exact ok_root_2_4_11_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix606)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix606)
            · exact ok_root_2_4_11_b12
            · exact ok_root_2_4_11_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix607)
            · exact ok_root_2_4_11_b14
            · exact ok_root_2_4_11_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1823)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1044)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix746)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix673)
            · exact ok_root_2_4_11_b16
            · exact ok_root_2_4_11_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix871)
            · exact ok_root_2_4_11_b18
            · exact ok_root_2_4_11_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1264)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1085)
            · exact ok_root_2_4_11_b20
            · exact ok_root_2_4_11_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1358)
            · exact ok_root_2_4_11_b22
            · exact ok_root_2_4_11_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2029)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1834)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1832)
            · exact ok_root_2_4_11_b24
            · exact ok_root_2_4_11_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1928)
            · exact ok_root_2_4_11_b26
            · exact ok_root_2_4_11_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2035)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2031)
            · exact ok_root_2_4_11_b28
            · exact ok_root_2_4_11_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2088)
            · exact ok_root_2_4_11_b30
            · exact ok_root_2_4_11_b31

theorem ok_root_2_4 : run_root_2 T4_4 suffix81 = some suffix2342 := by
  have h12 : allH [] run_root_2_4 suffix2342 = some suffix2342 := rfl
  have h11 := prepend (f := run_root_2_4) ok_root_2_4_11 h12
  have h10 := prepend (f := run_root_2_4) ok_root_2_4_10 h11
  have h9 := prepend (f := run_root_2_4) ok_root_2_4_9 h10
  have h8 := prepend (f := run_root_2_4) ok_root_2_4_8 h9
  have h7 := prepend (f := run_root_2_4) ok_root_2_4_7 h8
  have h6 := prepend (f := run_root_2_4) ok_root_2_4_6 h7
  have h5 := prepend (f := run_root_2_4) ok_root_2_4_5 h6
  have h4 := prepend (f := run_root_2_4) ok_root_2_4_4 h5
  have h3 := prepend (f := run_root_2_4) ok_root_2_4_3 h4
  have h2 := prepend (f := run_root_2_4) ok_root_2_4_2 h3
  have h1 := prepend (f := run_root_2_4) ok_root_2_4_1 h2
  have h0 := prepend (f := run_root_2_4) ok_root_2_4_0 h1
  exact h0

theorem ok_root_2_5 : run_root_2 T4_5 suffix2342 = some suffix2545 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([0, 2966499969984785010, 0, 3718222874644843234, 4195350958415275706, 3574966529057597802, 4610023733366401178, 4520005006583409306, 4422398499078683910, 0, 3255016218157370322, 13, 3484185228076338074, 13, 3809574698583133010, 4250839852818689214, 21, 0, 13, 3745710664894540602, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 4196070627858016522, 4088358362384108098, 21, 21, 4041927894664165450, 4123414899888974210, 21, 21, 3601393167563844194, 3700951745869147058, 13, 21, 13, 3573887784943585962, 13, 13, 4222872323857730426, 21, 21, 3408305732055550810, 3944366028646075566, 3782113296985704930, 3416552069792803418, 3709391598343891818, 13, 21, 3344808105066303362, 3817847425123551490, 0, 1143804360400156890, 0, 13, 1949579257121098562, 13, 3224574086298055146, 0, 2481048842782423466, 2508502003322873594, 2769332824420108466, 0, 3066947031160058126, 0, 2994000953666328810, 3291282560473324178, 3510934146999556474, 3381699176901956086, 3273041366215427554, 4609778426125742774, 3373191890910737426, 3593525671154739026, 3898507598524519206, 4285729204826486218, 0, 13, 17, 2238285026140243754, 17, 13, 0, 2490125561048656634, 2841529476757130294, 13, 17, 2490486768049342674, 2868789299495397970, 17, 2625339103962343970, 3012842185542790010, 0, 13, 2723916918949807578, 13, 0, 13, 13, 13, 13, 13, 0, 13, 13, 13, 13, 13, 13, 13, 13, 4134044978138698670, 4143307443908937106, 17, 3916697918575588358, 4006963424724727114, 4592699656721650606, 13, 3638490689629079474, 17, 17, 13, 13, 13, 13, 0, 3692235023323113842, 3467029108941670946, 13, 3745798625942338042, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3782835322617137042, 3512470236594931930, 17, 17, 4142392470357919426, 4178782061213657178, 4610907671903622418, 4457926288021874330, 3719968975990466906, 3530818289646996106, 17, 17, 3556621054248683666, 3656082875555940858, 13, 4241656379911800842, 3638261991802037706, 3845533127286359930, 3281426489096816290, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3970186960159676010, 4069547626447599530, 13, 4547254642013263378, 13, 3969580030001289010, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3862681111434446546, 13, 3038905009864387106, 13, 13, 13, 13, 13, 13, 3484633829592106882] ++ tail) = some tail from by
      intro tail
      rfl) suffix2545
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix2545 = some suffix2545 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2545
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix2545 = some suffix2545 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2545
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix2545 = some suffix2545 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2545
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix2545 = some suffix2545 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2545
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix2545 = some suffix2545 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2545
  | decide +kernel

theorem ok_root_2_11 : run_root_2 T4_11 suffix2545 = some suffix2545 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2545
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix71 = some suffix2545 := by
  have h12 : allH [] run_root_2 suffix2545 = some suffix2545 := rfl
  have h11 := prepend (f := run_root_2) ok_root_2_11 h12
  have h10 := prepend (f := run_root_2) ok_root_2_10 h11
  have h9 := prepend (f := run_root_2) ok_root_2_9 h10
  have h8 := prepend (f := run_root_2) ok_root_2_8 h9
  have h7 := prepend (f := run_root_2) ok_root_2_7 h8
  have h6 := prepend (f := run_root_2) ok_root_2_6 h7
  have h5 := prepend (f := run_root_2) ok_root_2_5 h6
  have h4 := prepend (f := run_root_2) ok_root_2_4 h5
  have h3 := prepend (f := run_root_2) ok_root_2_3 h4
  have h2 := prepend (f := run_root_2) ok_root_2_2 h3
  have h1 := prepend (f := run_root_2) ok_root_2_1 h2
  have h0 := prepend (f := run_root_2) ok_root_2_0 h1
  exact h0

noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_2.v).add T2_11.v).add T3_3.v).add v.v) T1_2 T2_11 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix2545 = some suffix2545 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2545
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix2545 = some suffix2545 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2545
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix2545 = some suffix2545 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2545
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix2545 = some suffix2547 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2547
  | decide +kernel

noncomputable def run_root_3_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_2.v).add T2_11.v).add T3_3.v).add T4_4.v).add v.v) T1_2 T2_11 T3_3 T4_4 v

theorem ok_root_3_4_0_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_3.l.v).add T4_4.l.v).add T5_0.l.v) T1_2.l T2_11.l T3_3.l T4_4.l T5_0.l suffix2548 = some suffix2549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_3.l.v).add T4_4.l.v).add T5_0.l.v) T1_2.l T2_11.l T3_3.l T4_4.l T5_0.l ([3634411292206697250] ++ tail) = some tail from by
      intro tail
      rfl) suffix2549
  | decide +kernel

theorem ok_root_3_4_0_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_3.l.v).add T4_4.l.v).add T5_0.r.v) T1_2.l T2_11.l T3_3.l T4_4.l T5_0.r suffix2549 = some suffix2549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_3.l.v).add T4_4.l.v).add T5_0.r.v) T1_2.l T2_11.l T3_3.l T4_4.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2549
  | decide +kernel

theorem ok_root_3_4_0_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_3.l.v).add T4_4.r.v).add T5_0.l.v) T1_2.l T2_11.l T3_3.l T4_4.r T5_0.l suffix2549 = some suffix2550 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_3.l.v).add T4_4.r.v).add T5_0.l.v) T1_2.l T2_11.l T3_3.l T4_4.r T5_0.l ([4607521452540275822] ++ tail) = some tail from by
      intro tail
      rfl) suffix2550
  | decide +kernel

theorem ok_root_3_4_0_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_3.l.v).add T4_4.r.v).add T5_0.r.v) T1_2.l T2_11.l T3_3.l T4_4.r T5_0.r suffix2550 = some suffix2551 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_3.l.v).add T4_4.r.v).add T5_0.r.v) T1_2.l T2_11.l T3_3.l T4_4.r T5_0.r ([4221764016871213970] ++ tail) = some tail from by
      intro tail
      rfl) suffix2551
  | decide +kernel

theorem ok_root_3_4_0_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_3.r.v).add T4_4.l.v).add T5_0.l.v) T1_2.l T2_11.l T3_3.r T4_4.l T5_0.l suffix2551 = some suffix2551 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_3.r.v).add T4_4.l.v).add T5_0.l.v) T1_2.l T2_11.l T3_3.r T4_4.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2551
  | decide +kernel

theorem ok_root_3_4_0_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_3.r.v).add T4_4.l.v).add T5_0.r.v) T1_2.l T2_11.l T3_3.r T4_4.l T5_0.r suffix2551 = some suffix2551 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_3.r.v).add T4_4.l.v).add T5_0.r.v) T1_2.l T2_11.l T3_3.r T4_4.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2551
  | decide +kernel

theorem ok_root_3_4_0_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_3.r.v).add T4_4.r.v).add T5_0.l.v) T1_2.l T2_11.l T3_3.r T4_4.r T5_0.l suffix2551 = some suffix2551 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_3.r.v).add T4_4.r.v).add T5_0.l.v) T1_2.l T2_11.l T3_3.r T4_4.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2551
  | decide +kernel

theorem ok_root_3_4_0_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_3.r.v).add T4_4.r.v).add T5_0.r.v) T1_2.l T2_11.l T3_3.r T4_4.r T5_0.r suffix2551 = some suffix2552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_3.r.v).add T4_4.r.v).add T5_0.r.v) T1_2.l T2_11.l T3_3.r T4_4.r T5_0.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2552
  | decide +kernel

theorem ok_root_3_4_0_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_3.l.v).add T4_4.l.v).add T5_0.l.v) T1_2.l T2_11.r T3_3.l T4_4.l T5_0.l suffix2552 = some suffix2552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_3.l.v).add T4_4.l.v).add T5_0.l.v) T1_2.l T2_11.r T3_3.l T4_4.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2552
  | decide +kernel

theorem ok_root_3_4_0_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_3.l.v).add T4_4.l.v).add T5_0.r.v) T1_2.l T2_11.r T3_3.l T4_4.l T5_0.r suffix2552 = some suffix2552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_3.l.v).add T4_4.l.v).add T5_0.r.v) T1_2.l T2_11.r T3_3.l T4_4.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2552
  | decide +kernel

theorem ok_root_3_4_0_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_3.l.v).add T4_4.r.v).add T5_0.l.v) T1_2.l T2_11.r T3_3.l T4_4.r T5_0.l suffix2552 = some suffix2552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_3.l.v).add T4_4.r.v).add T5_0.l.v) T1_2.l T2_11.r T3_3.l T4_4.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2552
  | decide +kernel

theorem ok_root_3_4_0_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_3.l.v).add T4_4.r.v).add T5_0.r.v) T1_2.l T2_11.r T3_3.l T4_4.r T5_0.r suffix2552 = some suffix2552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_3.l.v).add T4_4.r.v).add T5_0.r.v) T1_2.l T2_11.r T3_3.l T4_4.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2552
  | decide +kernel

theorem ok_root_3_4_0_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_3.r.v).add T4_4.l.v).add T5_0.l.v) T1_2.l T2_11.r T3_3.r T4_4.l T5_0.l suffix2552 = some suffix2552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_3.r.v).add T4_4.l.v).add T5_0.l.v) T1_2.l T2_11.r T3_3.r T4_4.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2552
  | decide +kernel

theorem ok_root_3_4_0_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_3.r.v).add T4_4.l.v).add T5_0.r.v) T1_2.l T2_11.r T3_3.r T4_4.l T5_0.r suffix2552 = some suffix2552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_3.r.v).add T4_4.l.v).add T5_0.r.v) T1_2.l T2_11.r T3_3.r T4_4.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2552
  | decide +kernel

theorem ok_root_3_4_0_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_3.r.v).add T4_4.r.v).add T5_0.l.v) T1_2.l T2_11.r T3_3.r T4_4.r T5_0.l suffix2552 = some suffix2552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_3.r.v).add T4_4.r.v).add T5_0.l.v) T1_2.l T2_11.r T3_3.r T4_4.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2552
  | decide +kernel

theorem ok_root_3_4_0_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_3.r.v).add T4_4.r.v).add T5_0.r.v) T1_2.l T2_11.r T3_3.r T4_4.r T5_0.r suffix2552 = some suffix2552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_3.r.v).add T4_4.r.v).add T5_0.r.v) T1_2.l T2_11.r T3_3.r T4_4.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2552
  | decide +kernel

theorem ok_root_3_4_0_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_3.l.v).add T4_4.l.v).add T5_0.l.v) T1_2.r T2_11.l T3_3.l T4_4.l T5_0.l suffix2552 = some suffix2591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_3.l.v).add T4_4.l.v).add T5_0.l.v) T1_2.r T2_11.l T3_3.l T4_4.l T5_0.l ([0, 17, 3035432481259810126, 17, 17, 17, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3161533974906539510, 17, 17, 17, 17, 17, 17, 1891967215274340350, 17, 17, 17, 17, 17, 17, 17, 17, 2476986549227572558, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2591
  | decide +kernel

theorem ok_root_3_4_0_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_3.l.v).add T4_4.l.v).add T5_0.r.v) T1_2.r T2_11.l T3_3.l T4_4.l T5_0.r suffix2591 = some suffix2598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_3.l.v).add T4_4.l.v).add T5_0.r.v) T1_2.r T2_11.l T3_3.l T4_4.l T5_0.r ([0, 3832568588807269894, 3769519752827596302, 17, 3616396893738994610, 4607487156722282062, 3305648202016967942] ++ tail) = some tail from by
      intro tail
      rfl) suffix2598
  | decide +kernel

theorem ok_root_3_4_0_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_3.l.v).add T4_4.r.v).add T5_0.l.v) T1_2.r T2_11.l T3_3.l T4_4.r T5_0.l suffix2598 = some suffix2836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_3.l.v).add T4_4.r.v).add T5_0.l.v) T1_2.r T2_11.l T3_3.l T4_4.r T5_0.l ([0, 3296641010682149738, 3895619279234719214, 4400021874960784266, 4607943689043950918, 17, 3152524839419673974, 3643742017884954622, 3815476878214716410, 3879121008773254350, 13, 13, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 4201864724645099170, 17, 17, 17, 17, 17, 17, 17, 667, 17, 17, 17, 17, 0, 17, 3833641929576594830, 4562714642605931082, 4041515640873466546, 17, 17, 17, 4607715197035977330, 17, 2937517606895190014, 3977175764419214558, 3834270210277596550, 17, 17, 17, 4112230727767030982, 3706469091959064970, 4607444128361016366, 4607610902705125282, 4599610881090554090, 17, 17, 17, 4607513888210352122, 667, 3297010591782449150, 4210871866634317510, 4446268041678556238, 17, 17, 17, 4300943177435953754, 0, 4607917825313462106, 4031060983521736706, 4256583831479384338, 4608511046120822690, 17, 4607390717822383138, 4607892171888514354, 17, 4363993624413566370, 4607531016905250466, 4608041143232042098, 21, 17, 17, 21, 0, 21, 4608431648810195586, 4059951749336881882, 21, 17, 4599309920209189570, 21, 21, 21, 21, 4608305141101418474, 4528124431803689266, 21, 21, 4607249451952338730, 4608085062917134418, 21, 21, 17, 17, 17, 4075763840865569042, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 667, 17, 17, 17, 17, 17, 17, 17, 2197761994225966350, 17, 17, 17, 0, 17, 3108139057440095990, 3118241395261014014, 17, 17, 17, 17, 2279775793803812854, 17, 17, 1891517910743576286, 1928655066275688446, 667, 3405980032217599998, 17, 17, 17, 3499302062115716350, 17, 2135080785754738686, 2172380909492310014, 17, 17, 17, 2558049354110738422, 0, 3643724632478972322, 3824202619404942066, 4175738563037493290, 4284233868782754098, 17, 17, 13, 13, 3153430141006928926, 13, 13, 13, 13, 13, 3841575711550478234, 4318956945005213946, 4607767854723282354, 4608278104857253610, 17, 17, 17, 4607319279958693474, 3269618198524901802, 3544337337246530498, 4229385831954954146, 4292920011258493178, 17, 17, 3985690427498813234, 4300942066046720042, 0, 3833944274588335126, 3843787102000307486, 4284840798622210618, 4132351901376445178, 17, 3797862701254409186, 4220985562112047490, 4158599271844231770, 3145051861866093838, 3145755548749684206, 3663388031088696114, 3672966975903071238, 13, 13, 13, 13, 4607917249862884066, 4429009329779985462, 4608915881097205810, 21, 4138813123337025826, 4607688422893116146, 4607908617620477818, 21, 3599242523298749854, 3654424811904036734, 4356652102550084194, 4411539722211298266, 3544337603609811770, 3689121001992658198, 4310556177969404242, 4284313033791330954, 17, 17, 17, 4210871129950874146] ++ tail) = some tail from by
      intro tail
      rfl) suffix2836
  | decide +kernel

theorem ok_root_3_4_0_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_3.l.v).add T4_4.r.v).add T5_0.r.v) T1_2.r T2_11.l T3_3.l T4_4.r T5_0.r suffix2836 = some suffix2859 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_3.l.v).add T4_4.r.v).add T5_0.r.v) T1_2.r T2_11.l T3_3.l T4_4.r T5_0.r ([0, 4391920680861306798, 4607292478376328854, 4293575319336160718, 4518214341017902286, 3915791920184036654, 13, 13, 4607417534442909126, 4608688303218576862, 4608433113492949906, 4174842920746543986, 4608111511466953918, 4607601522936285858, 4608678713077566346, 4382509365049511934, 4608925063810334678, 4608696082084375790, 4609435005026340198, 4129806310711782630, 4608198759881109102, 4607776702236945354, 4608827568544607374] ++ tail) = some tail from by
      intro tail
      rfl) suffix2859
  | decide +kernel

theorem ok_root_3_4_0_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_3.r.v).add T4_4.l.v).add T5_0.l.v) T1_2.r T2_11.l T3_3.r T4_4.l T5_0.l suffix2859 = some suffix2860 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_3.r.v).add T4_4.l.v).add T5_0.l.v) T1_2.r T2_11.l T3_3.r T4_4.l T5_0.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2860
  | decide +kernel

theorem ok_root_3_4_0_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_3.r.v).add T4_4.l.v).add T5_0.r.v) T1_2.r T2_11.l T3_3.r T4_4.l T5_0.r suffix2860 = some suffix2872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_3.r.v).add T4_4.l.v).add T5_0.r.v) T1_2.r T2_11.l T3_3.r T4_4.l T5_0.r ([0, 13, 13, 17, 4093777496739220774, 17, 4571158713324588286, 13, 17, 13, 17, 4282927873777618574] ++ tail) = some tail from by
      intro tail
      rfl) suffix2872
  | decide +kernel

theorem ok_root_3_4_0_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_3.r.v).add T4_4.r.v).add T5_0.l.v) T1_2.r T2_11.l T3_3.r T4_4.r T5_0.l suffix2872 = some suffix2877 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_3.r.v).add T4_4.r.v).add T5_0.l.v) T1_2.r T2_11.l T3_3.r T4_4.r T5_0.l ([0, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2877
  | decide +kernel

theorem ok_root_3_4_0_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_3.r.v).add T4_4.r.v).add T5_0.r.v) T1_2.r T2_11.l T3_3.r T4_4.r T5_0.r suffix2877 = some suffix2897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_3.r.v).add T4_4.r.v).add T5_0.r.v) T1_2.r T2_11.l T3_3.r T4_4.r T5_0.r ([0, 13, 13, 13, 13, 3895619615504058954, 4607688801427876842, 4363993658688358874, 4608207684715006690, 17, 13, 4607899418261072482, 17, 4580649010567941438, 4436050690404256458, 4545244735851695050, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2897
  | decide +kernel

theorem ok_root_3_4_0_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_3.l.v).add T4_4.l.v).add T5_0.l.v) T1_2.r T2_11.r T3_3.l T4_4.l T5_0.l suffix2897 = some suffix2897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_3.l.v).add T4_4.l.v).add T5_0.l.v) T1_2.r T2_11.r T3_3.l T4_4.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2897
  | decide +kernel

theorem ok_root_3_4_0_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_3.l.v).add T4_4.l.v).add T5_0.r.v) T1_2.r T2_11.r T3_3.l T4_4.l T5_0.r suffix2897 = some suffix2897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_3.l.v).add T4_4.l.v).add T5_0.r.v) T1_2.r T2_11.r T3_3.l T4_4.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2897
  | decide +kernel

theorem ok_root_3_4_0_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_3.l.v).add T4_4.r.v).add T5_0.l.v) T1_2.r T2_11.r T3_3.l T4_4.r T5_0.l suffix2897 = some suffix2959 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_3.l.v).add T4_4.r.v).add T5_0.l.v) T1_2.r T2_11.r T3_3.l T4_4.r T5_0.l ([0, 13, 13, 2531028237965454766, 3026705439541710846, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 2666135496710241218, 2648499218116050302, 3500075371548154226, 3518498787929922202, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 2622225287629082398, 2596175855015440382, 3546092131186609114, 3573835007944903958, 2882378535533968694, 2829188560424226422, 3590217732504025802, 3563860239242542026, 1937867320892903422, 13, 2965813874452196862, 13, 13, 13, 13, 17, 13, 4363992547055020986, 13, 3361558896645721214, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2959
  | decide +kernel

theorem ok_root_3_4_0_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_3.l.v).add T4_4.r.v).add T5_0.r.v) T1_2.r T2_11.r T3_3.l T4_4.r T5_0.r suffix2959 = some suffix2966 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_3.l.v).add T4_4.r.v).add T5_0.r.v) T1_2.r T2_11.r T3_3.l T4_4.r T5_0.r ([0, 4311827213132156390, 4609680523115294374, 3931647060085952342, 4292911215709260950, 4203749618344651990, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2966
  | decide +kernel

theorem ok_root_3_4_0_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_3.r.v).add T4_4.l.v).add T5_0.l.v) T1_2.r T2_11.r T3_3.r T4_4.l T5_0.l suffix2966 = some suffix2966 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_3.r.v).add T4_4.l.v).add T5_0.l.v) T1_2.r T2_11.r T3_3.r T4_4.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2966
  | decide +kernel

theorem ok_root_3_4_0_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_3.r.v).add T4_4.l.v).add T5_0.r.v) T1_2.r T2_11.r T3_3.r T4_4.l T5_0.r suffix2966 = some suffix2966 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_3.r.v).add T4_4.l.v).add T5_0.r.v) T1_2.r T2_11.r T3_3.r T4_4.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2966
  | decide +kernel

theorem ok_root_3_4_0_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_3.r.v).add T4_4.r.v).add T5_0.l.v) T1_2.r T2_11.r T3_3.r T4_4.r T5_0.l suffix2966 = some suffix2967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_3.r.v).add T4_4.r.v).add T5_0.l.v) T1_2.r T2_11.r T3_3.r T4_4.r T5_0.l ([1662048173326732106] ++ tail) = some tail from by
      intro tail
      rfl) suffix2967
  | decide +kernel

theorem ok_root_3_4_0_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_3.r.v).add T4_4.r.v).add T5_0.r.v) T1_2.r T2_11.r T3_3.r T4_4.r T5_0.r suffix2967 = some suffix2973 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_3.r.v).add T4_4.r.v).add T5_0.r.v) T1_2.r T2_11.r T3_3.r T4_4.r T5_0.r ([0, 13, 13, 4041145043147598818, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2973
  | decide +kernel

theorem ok_root_3_4_0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_2.v).add T2_11.v).add T3_3.v).add T4_4.v).add T5_0.v) T1_2 T2_11 T3_3 T4_4 T5_0 suffix2547 = some suffix2973 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_2 T2_11 T3_3 T4_4 T5_0 suffix2548 = some suffix2973
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2552)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2552)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2551)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2549)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2549)
            · exact ok_root_3_4_0_b0
            · exact ok_root_3_4_0_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2550)
            · exact ok_root_3_4_0_b2
            · exact ok_root_3_4_0_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2551)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2551)
            · exact ok_root_3_4_0_b4
            · exact ok_root_3_4_0_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2551)
            · exact ok_root_3_4_0_b6
            · exact ok_root_3_4_0_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2552)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2552)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2552)
            · exact ok_root_3_4_0_b8
            · exact ok_root_3_4_0_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2552)
            · exact ok_root_3_4_0_b10
            · exact ok_root_3_4_0_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2552)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2552)
            · exact ok_root_3_4_0_b12
            · exact ok_root_3_4_0_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2552)
            · exact ok_root_3_4_0_b14
            · exact ok_root_3_4_0_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2897)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2859)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2598)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2591)
            · exact ok_root_3_4_0_b16
            · exact ok_root_3_4_0_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2836)
            · exact ok_root_3_4_0_b18
            · exact ok_root_3_4_0_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2872)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2860)
            · exact ok_root_3_4_0_b20
            · exact ok_root_3_4_0_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2877)
            · exact ok_root_3_4_0_b22
            · exact ok_root_3_4_0_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2966)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2897)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2897)
            · exact ok_root_3_4_0_b24
            · exact ok_root_3_4_0_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2959)
            · exact ok_root_3_4_0_b26
            · exact ok_root_3_4_0_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2966)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2966)
            · exact ok_root_3_4_0_b28
            · exact ok_root_3_4_0_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2967)
            · exact ok_root_3_4_0_b30
            · exact ok_root_3_4_0_b31

theorem ok_root_3_4_1 : run_root_3_4 T5_1 suffix2973 = some suffix3006 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_1 ([0, 13, 4608371344585018306, 0, 4609171191198485750, 4609619113455340798, 0, 4608581226802744630, 13, 13, 13, 13, 0, 13, 13, 4608897834301844566, 4609258405073570714, 13, 13, 4194803991624288906, 4006294921838594762, 4239752027076201646, 4222027899385023434, 13, 13, 13, 13, 4591279088648965034, 0, 0, 3870808701461875674, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3006
  | decide +kernel

theorem ok_root_3_4_2 : run_root_3_4 T5_2 suffix3006 = some suffix3006 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3006
  | decide +kernel

theorem ok_root_3_4_3 : run_root_3_4 T5_3 suffix3006 = some suffix3006 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3006
  | decide +kernel

theorem ok_root_3_4_4 : run_root_3_4 T5_4 suffix3006 = some suffix3006 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3006
  | decide +kernel

theorem ok_root_3_4_5 : run_root_3_4 T5_5 suffix3006 = some suffix3006 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3006
  | decide +kernel

theorem ok_root_3_4_6 : run_root_3_4 T5_6 suffix3006 = some suffix3006 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3006
  | decide +kernel

theorem ok_root_3_4_7 : run_root_3_4 T5_7 suffix3006 = some suffix3006 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3006
  | decide +kernel

theorem ok_root_3_4_8 : run_root_3_4 T5_8 suffix3006 = some suffix3006 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3006
  | decide +kernel

theorem ok_root_3_4_9 : run_root_3_4 T5_9 suffix3006 = some suffix3006 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3006
  | decide +kernel

theorem ok_root_3_4_10 : run_root_3_4 T5_10 suffix3006 = some suffix3006 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3006
  | decide +kernel

theorem ok_root_3_4_11 : run_root_3_4 T5_11 suffix3006 = some suffix3028 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_11 ([0, 0, 17, 17, 17, 17, 0, 17, 17, 13, 17, 3017418487366543410, 3949663060258788850, 2449964144912562178, 2720180354033830266, 4003704569187005506, 4039733889432180594, 0, 2152725792368417778, 13, 3441669314458896730, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3028
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix2547 = some suffix3028 := by
  have h12 : allH [] run_root_3_4 suffix3028 = some suffix3028 := rfl
  have h11 := prepend (f := run_root_3_4) ok_root_3_4_11 h12
  have h10 := prepend (f := run_root_3_4) ok_root_3_4_10 h11
  have h9 := prepend (f := run_root_3_4) ok_root_3_4_9 h10
  have h8 := prepend (f := run_root_3_4) ok_root_3_4_8 h9
  have h7 := prepend (f := run_root_3_4) ok_root_3_4_7 h8
  have h6 := prepend (f := run_root_3_4) ok_root_3_4_6 h7
  have h5 := prepend (f := run_root_3_4) ok_root_3_4_5 h6
  have h4 := prepend (f := run_root_3_4) ok_root_3_4_4 h5
  have h3 := prepend (f := run_root_3_4) ok_root_3_4_3 h4
  have h2 := prepend (f := run_root_3_4) ok_root_3_4_2 h3
  have h1 := prepend (f := run_root_3_4) ok_root_3_4_1 h2
  have h0 := prepend (f := run_root_3_4) ok_root_3_4_0 h1
  exact h0

theorem ok_root_3_5 : run_root_3 T4_5 suffix3028 = some suffix3129 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([0, 13, 13, 0, 4608327217715598834, 21, 4608590091759101858, 4608950859817666962, 4607416157718263618, 4607882255605270770, 0, 21, 4609434730291792642, 4608607717960534610, 4609363983892523874, 0, 0, 4607785309645400538, 4446724095704902322, 13, 0, 13, 13, 13, 4023552857195743490, 4185902345653365354, 4096182196986521546, 21, 13, 4401085567839365610, 13, 13, 13, 13, 13, 13, 13, 13, 13, 0, 13, 4348392571574143898, 4555927589874216086, 21, 4275604902386174682, 4195129446948236154, 21, 21, 3880097375709907842, 3952374871872260730, 13, 3861924647559727994, 13, 13, 3871134157356755146, 3907277303299639778, 4607574582124177762, 0, 13, 4050565658547981026, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3708890221578881466, 0, 3209430467323660810, 0, 4177282173963127562, 13, 3754207692024236706, 4609390381737880346, 0, 3889034206011116322, 21, 13, 13, 13, 3610145280573663890, 13, 13, 13, 13, 13, 13, 3925203740920728170, 4415749799369542010, 0, 0, 4608475511242700058, 0, 3843382484207937402, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3129
  | decide +kernel

theorem ok_root_3_6 : run_root_3 T4_6 suffix3129 = some suffix3130 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_6 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3130
  | decide +kernel

theorem ok_root_3_7 : run_root_3 T4_7 suffix3130 = some suffix3130 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3130
  | decide +kernel

theorem ok_root_3_8 : run_root_3 T4_8 suffix3130 = some suffix3130 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3130
  | decide +kernel

theorem ok_root_3_9 : run_root_3 T4_9 suffix3130 = some suffix3130 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3130
  | decide +kernel

theorem ok_root_3_10 : run_root_3 T4_10 suffix3130 = some suffix3130 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3130
  | decide +kernel


end MUB6Joint.Seed0Native.Slab02_11
