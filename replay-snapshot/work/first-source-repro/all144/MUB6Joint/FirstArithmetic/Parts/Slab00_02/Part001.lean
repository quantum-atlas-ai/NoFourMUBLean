import MUB6Joint.FirstArithmetic.Parts.Slab00_02.Part000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab00_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_10_7_2_b30_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_2.l.r.v) T1_0.r.r T2_2.r.r T3_10.r.r T4_7.r.l T5_2.l.r suffix1225 = some suffix1243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_2.l.r.v) T1_0.r.r T2_2.r.r T3_10.r.r T4_7.r.l T5_2.l.r ([0, 9, 9, 9, 9, 5, 3270701188521139318, 2568857275112364874, 3387214340032568510, 2514541615574424362, 5, 5, 3500190877177880302, 2784871435225537822, 9, 9, 9, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1243
  | decide +kernel

theorem ok_root_10_7_2_b30_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_2.l.l.v) T1_0.r.r T2_2.r.r T3_10.r.r T4_7.r.r T5_2.l.l suffix1243 = some suffix1244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_2.l.l.v) T1_0.r.r T2_2.r.r T3_10.r.r T4_7.r.r T5_2.l.l ([3053446409020673046] ++ tail) = some tail from by
      intro tail
      rfl) suffix1244
  | decide +kernel

theorem ok_root_10_7_2_b30_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_2.l.r.v) T1_0.r.r T2_2.r.r T3_10.r.r T4_7.r.r T5_2.l.r suffix1244 = some suffix1269 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_2.l.r.v) T1_0.r.r T2_2.r.r T3_10.r.r T4_7.r.r T5_2.l.r ([0, 3008508003780402566, 2315987777142922226, 17, 2180427073116445838, 3198063301116305174, 5, 17, 2540978324398677518, 3332669981917019310, 2415044910152424274, 3053447070805392378, 2234232868857453570, 3652706351387271166, 2766549319531109782, 3499302737945288614, 2721060522068811398, 3458771063616928234, 2882909192987883866, 17, 2792388848804731194, 3796540442821164334, 3081374820827405282, 17, 3125865648463289438] ++ tail) = some tail from by
      intro tail
      rfl) suffix1269
  | decide +kernel

theorem ok_root_10_7_2_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_2.r.v).add T3_10.r.v).add T4_7.r.v).add T5_2.l.v) T1_0.r T2_2.r T3_10.r T4_7.r T5_2.l suffix926 = some suffix1269 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_0.r T2_2.r T3_10.r T4_7.r T5_2.l suffix927 = some suffix1269
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix938)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix935)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix931)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix929)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix928)
            · exact ok_root_10_7_2_b30_b0
            · exact ok_root_10_7_2_b30_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix930)
            · exact ok_root_10_7_2_b30_b2
            · exact ok_root_10_7_2_b30_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix933)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix932)
            · exact ok_root_10_7_2_b30_b4
            · exact ok_root_10_7_2_b30_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix934)
            · exact ok_root_10_7_2_b30_b6
            · exact ok_root_10_7_2_b30_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix937)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix936)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix935)
            · exact ok_root_10_7_2_b30_b8
            · exact ok_root_10_7_2_b30_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix936)
            · exact ok_root_10_7_2_b30_b10
            · exact ok_root_10_7_2_b30_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix937)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix937)
            · exact ok_root_10_7_2_b30_b12
            · exact ok_root_10_7_2_b30_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix937)
            · exact ok_root_10_7_2_b30_b14
            · exact ok_root_10_7_2_b30_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1182)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1064)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1004)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix971)
            · exact ok_root_10_7_2_b30_b16
            · exact ok_root_10_7_2_b30_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1031)
            · exact ok_root_10_7_2_b30_b18
            · exact ok_root_10_7_2_b30_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1121)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1088)
            · exact ok_root_10_7_2_b30_b20
            · exact ok_root_10_7_2_b30_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1149)
            · exact ok_root_10_7_2_b30_b22
            · exact ok_root_10_7_2_b30_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1224)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1202)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1183)
            · exact ok_root_10_7_2_b30_b24
            · exact ok_root_10_7_2_b30_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1203)
            · exact ok_root_10_7_2_b30_b26
            · exact ok_root_10_7_2_b30_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1243)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1225)
            · exact ok_root_10_7_2_b30_b28
            · exact ok_root_10_7_2_b30_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1244)
            · exact ok_root_10_7_2_b30_b30
            · exact ok_root_10_7_2_b30_b31

theorem ok_root_10_7_2_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_2.r.v).add T3_10.r.v).add T4_7.r.v).add T5_2.r.v) T1_0.r T2_2.r T3_10.r T4_7.r T5_2.r suffix1269 = some suffix1376 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_2.r.v).add T3_10.r.v).add T4_7.r.v).add T5_2.r.v) T1_0.r T2_2.r T3_10.r T4_7.r T5_2.r ([0, 322292206046027062, 6618380245556654, 1326567997283769782, 1006522539083570934, 1758175102215658654, 7638375087790802, 0, 21, 21, 754348100482505386, 312819853201357538, 7770847939746434, 21, 205393168950371562, 21, 214400368287897810, 97737786224056458, 178169260777756794, 21, 0, 5, 1209650509011492246, 953191912863440078, 5, 5, 5, 5, 1650607431497030702, 5, 5, 1246092430193728934, 953534779960073406, 872390744411741694, 584367475852844254, 5, 1525183407695339318, 1201126991349161462, 1732015006054095866, 5, 1497792915911482354, 1151341547795520322, 5, 1957071592752160118, 5, 971487597396237390, 0, 898876038417751574, 21, 466478053980118766, 21, 1461711118484381430, 5, 1209448198494494654, 917048796372803174, 1434329345375083630, 1123959447765392314, 1141437353429048566, 817662197160221702, 5, 5, 1677356324347715094, 1353502072019885326, 314050394462363334, 62117482739014966, 7709163124055726, 21, 1236988464805724158, 899474051947306598, 1025240340577427454, 485239990893158182, 1159970540903996462, 791097927371070274, 646446375222910166, 286730442994883458, 1776848657484619238, 1398898544747748550, 1515534609306099374, 1115163268357299502, 494088929746623830, 1245547902860793586, 699830354697418450, 2020122297225976434, 5, 0, 1857263073245534994, 1658867474361228130, 5, 2064270068509842622, 5, 1767375906059328058, 1344548014882036154, 1460858907839699554, 1006690511404145058, 2190722452605115454, 5, 2046396407388052646, 1596573371229805474, 2235275287300413618, 5, 2072754678487062650, 1560123006733260826, 5, 5, 2451245411071957778, 5, 1416842974205057658] ++ tail) = some tail from by
      intro tail
      rfl) suffix1376
  | decide +kernel

theorem ok_root_10_7_2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_2.v).add T3_10.v).add T4_7.v).add T5_2.v) T1_0 T2_2 T3_10 T4_7 T5_2 suffix330 = some suffix1376 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_0 T2_2 T3_10 T4_7 T5_2 suffix331 = some suffix1376
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix341)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix337)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix333)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix332)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix332)
            · exact ok_root_10_7_2_b0
            · exact ok_root_10_7_2_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix333)
            · exact ok_root_10_7_2_b2
            · exact ok_root_10_7_2_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix335)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix334)
            · exact ok_root_10_7_2_b4
            · exact ok_root_10_7_2_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix336)
            · exact ok_root_10_7_2_b6
            · exact ok_root_10_7_2_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix338)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix338)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix338)
            · exact ok_root_10_7_2_b8
            · exact ok_root_10_7_2_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix338)
            · exact ok_root_10_7_2_b10
            · exact ok_root_10_7_2_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix339)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix339)
            · exact ok_root_10_7_2_b12
            · exact ok_root_10_7_2_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix340)
            · exact ok_root_10_7_2_b14
            · exact ok_root_10_7_2_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix732)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix429)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix387)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix386)
            · exact ok_root_10_7_2_b16
            · exact ok_root_10_7_2_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix428)
            · exact ok_root_10_7_2_b18
            · exact ok_root_10_7_2_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix499)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix495)
            · exact ok_root_10_7_2_b20
            · exact ok_root_10_7_2_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix724)
            · exact ok_root_10_7_2_b22
            · exact ok_root_10_7_2_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix855)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix777)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix776)
            · exact ok_root_10_7_2_b24
            · exact ok_root_10_7_2_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix851)
            · exact ok_root_10_7_2_b26
            · exact ok_root_10_7_2_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix926)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix920)
            · exact ok_root_10_7_2_b28
            · exact ok_root_10_7_2_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1269)
            · exact ok_root_10_7_2_b30
            · exact ok_root_10_7_2_b31

theorem ok_root_10_7_3 : run_root_10_7 T5_3 suffix1376 = some suffix1378 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_3 ([0, 142957495587970018] ++ tail) = some tail from by
      intro tail
      rfl) suffix1378
  | decide +kernel

theorem ok_root_10_7_4 : run_root_10_7 T5_4 suffix1378 = some suffix1378 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1378
  | decide +kernel

theorem ok_root_10_7_5 : run_root_10_7 T5_5 suffix1378 = some suffix1378 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1378
  | decide +kernel

theorem ok_root_10_7_6 : run_root_10_7 T5_6 suffix1378 = some suffix1378 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1378
  | decide +kernel

theorem ok_root_10_7_7 : run_root_10_7 T5_7 suffix1378 = some suffix1378 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1378
  | decide +kernel

theorem ok_root_10_7_8 : run_root_10_7 T5_8 suffix1378 = some suffix1378 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1378
  | decide +kernel

theorem ok_root_10_7_9 : run_root_10_7 T5_9 suffix1378 = some suffix1378 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1378
  | decide +kernel

theorem ok_root_10_7_10 : run_root_10_7 T5_10 suffix1378 = some suffix1379 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_10 ([4310303490350790650] ++ tail) = some tail from by
      intro tail
      rfl) suffix1379
  | decide +kernel

theorem ok_root_10_7_11 : run_root_10_7 T5_11 suffix1379 = some suffix1380 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_11 ([3742497236235843898] ++ tail) = some tail from by
      intro tail
      rfl) suffix1380
  | decide +kernel

theorem ok_root_10_7 : run_root_10 T4_7 suffix219 = some suffix1380 := by
  have h12 : allH [] run_root_10_7 suffix1380 = some suffix1380 := rfl
  have h11 := prepend (f := run_root_10_7) ok_root_10_7_11 h12
  have h10 := prepend (f := run_root_10_7) ok_root_10_7_10 h11
  have h9 := prepend (f := run_root_10_7) ok_root_10_7_9 h10
  have h8 := prepend (f := run_root_10_7) ok_root_10_7_8 h9
  have h7 := prepend (f := run_root_10_7) ok_root_10_7_7 h8
  have h6 := prepend (f := run_root_10_7) ok_root_10_7_6 h7
  have h5 := prepend (f := run_root_10_7) ok_root_10_7_5 h6
  have h4 := prepend (f := run_root_10_7) ok_root_10_7_4 h5
  have h3 := prepend (f := run_root_10_7) ok_root_10_7_3 h4
  have h2 := prepend (f := run_root_10_7) ok_root_10_7_2 h3
  have h1 := prepend (f := run_root_10_7) ok_root_10_7_1 h2
  have h0 := prepend (f := run_root_10_7) ok_root_10_7_0 h1
  exact h0

theorem ok_root_10_8 : run_root_10 T4_8 suffix1380 = some suffix1499 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_8 ([3062453470212790770, 0, 1049344497474861866, 1810452211272744350, 2476985682064718498, 0, 293576711245647870, 5567322915285662, 0, 752319032529195006, 1, 1, 590259332914757630, 6406512262696414, 1757540081195470846, 943339505637576702, 0, 169495207506915326, 0, 1396122836706949178, 5215257257006962, 0, 292742040588496766, 17, 1423936494762975230, 1900525573729557338, 0, 653592625170345982, 6302003643870662, 17, 446560049734196382, 5870754242893858, 21, 5241377863405486, 6838349882985338, 5074432099147638, 6636073868684186, 698066445345690970, 231280070472680738, 1576267363016534770, 257870659669584330, 17, 176599157771995738, 2404928190509846246, 0, 1, 879990766259838974, 1, 1, 17, 1270788273790345214, 1, 2000779568033841150, 1, 1135446430969348094, 556180141530984446, 1505356910174662654, 384823663525605374, 1, 1587459659765223422, 1, 1, 1828468829649599950, 960189527069679614, 17, 752742666366898174, 2756974247373189118, 2019022441171042302, 17, 1856681945670414334, 1369427302808825854, 1837476313395710082, 17, 0, 17, 17, 17, 1990598971831622734, 17, 17, 2621339481755672574, 17, 17, 17, 17, 0, 699838367558533118, 6565705945975586, 0, 7005716627980246, 1, 735885092215332326, 1442984683385134838, 1105716376313535902, 1163515494939033598, 7480516002389502, 21, 7278240021728686, 826967822260879358, 7924787317932030, 655690474783178750, 7726900810694486, 132825400836627846, 52429110496320378, 87560705801059670, 13, 1150558712159543294, 718820490642202094, 961205397782740990, 169320269989551926, 7507170895871614, 357398124204257278, 717075094338750466, 1325052161624645006, 952629834779990946, 1261289368636714430, 0, 3851534728971721058, 3760512287244319210] ++ tail) = some tail from by
      intro tail
      rfl) suffix1499
  | decide +kernel

theorem ok_root_10_9 : run_root_10 T4_9 suffix1499 = some suffix1499 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1499
  | decide +kernel

theorem ok_root_10_10 : run_root_10 T4_10 suffix1499 = some suffix1499 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1499
  | decide +kernel

theorem ok_root_10_11 : run_root_10 T4_11 suffix1499 = some suffix1499 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1499
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix201 = some suffix1499 := by
  have h12 : allH [] run_root_10 suffix1499 = some suffix1499 := rfl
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

theorem ok_root_11 : run_root T3_11 suffix1499 = some suffix1587 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([2678076913917894470, 0, 2181325523582971406, 2603735901098601998, 0, 1488221435096588286, 1006979385946841086, 1525013839162306558, 944662340169637854, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1390277410909634558, 1291031427920035838, 782485919734366206, 2416700315102355230, 5, 0, 5, 1, 2838965753235042302, 2353290451785875454, 2793428834573692926, 2271803883704221694, 1, 2857245310474788310, 2946499558294691798, 0, 5, 1912387216600997414, 5, 1714044475442995086, 1408116798242430422, 1, 5, 5, 2308044732267240662, 5, 5, 5, 0, 1921448025461365650, 0, 0, 0, 1, 0, 1191767852756975614, 1, 0, 1, 1, 2190290901590495230, 1, 1, 2846659967883886590, 17, 0, 1524198906727047166, 1569577821167575038, 1079266515049520958, 1470120719085895678, 844833421309345790, 1, 1750223235053526830, 1, 1587935683417399294, 2190371089173978758, 1776822994694315190, 2027445984040460286, 1470147812409745006, 2541950394485972726, 5, 2487362227385139198, 2055782279724146302, 2523286822923845102, 2758537073244773838, 0, 1912203962308631774, 1992900005996002774, 2560678044599589966, 2740567783799528782] ++ tail) = some tail from by
      intro tail
      rfl) suffix1587
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_0.v).add T2_2.v) T1_0 T2_2 L3 L4 L5 suffix0 = some suffix1587 := by
  have h12 : allH [] run_root suffix1587 = some suffix1587 := rfl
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


end MUB6Joint.Seed0Native.Slab00_02
