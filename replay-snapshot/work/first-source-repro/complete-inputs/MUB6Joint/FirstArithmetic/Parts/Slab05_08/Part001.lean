import MUB6Joint.FirstArithmetic.Parts.Slab05_08.Part000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab05_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_7_3_7_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_7.r.v).add T4_3.r.v).add T5_7.l.v) T1_5.r T2_8.r T3_7.r T4_3.r T5_7.l suffix1108 = some suffix1109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_7.r.v).add T4_3.r.v).add T5_7.l.v) T1_5.r T2_8.r T3_7.r T4_3.r T5_7.l ([1993934586580563538] ++ tail) = some tail from by
      intro tail
      rfl) suffix1109
  | decide +kernel

theorem ok_root_7_3_7_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_7.r.v).add T4_3.r.v).add T5_7.r.v) T1_5.r T2_8.r T3_7.r T4_3.r T5_7.r suffix1109 = some suffix1114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_7.r.v).add T4_3.r.v).add T5_7.r.v) T1_5.r T2_8.r T3_7.r T4_3.r T5_7.r ([0, 5, 5, 2002800018624231178, 1070203070475925082] ++ tail) = some tail from by
      intro tail
      rfl) suffix1114
  | decide +kernel

theorem ok_root_7_3_7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_5.v).add T2_8.v).add T3_7.v).add T4_3.v).add T5_7.v) T1_5 T2_8 T3_7 T4_3 T5_7 suffix173 = some suffix1114 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_5 T2_8 T3_7 T4_3 T5_7 suffix174 = some suffix1114
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1009)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix518)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix208)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix204)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix195)
            · exact ok_root_7_3_7_b0
            · exact ok_root_7_3_7_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix205)
            · exact ok_root_7_3_7_b2
            · exact ok_root_7_3_7_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix486)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix337)
            · exact ok_root_7_3_7_b4
            · exact ok_root_7_3_7_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix505)
            · exact ok_root_7_3_7_b6
            · exact ok_root_7_3_7_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix540)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix534)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix523)
            · exact ok_root_7_3_7_b8
            · exact ok_root_7_3_7_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix535)
            · exact ok_root_7_3_7_b10
            · exact ok_root_7_3_7_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix983)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix587)
            · exact ok_root_7_3_7_b12
            · exact ok_root_7_3_7_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix988)
            · exact ok_root_7_3_7_b14
            · exact ok_root_7_3_7_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1039)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1009)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1009)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1009)
            · exact ok_root_7_3_7_b16
            · exact ok_root_7_3_7_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1009)
            · exact ok_root_7_3_7_b18
            · exact ok_root_7_3_7_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1034)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1024)
            · exact ok_root_7_3_7_b20
            · exact ok_root_7_3_7_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1035)
            · exact ok_root_7_3_7_b22
            · exact ok_root_7_3_7_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1039)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1039)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1039)
            · exact ok_root_7_3_7_b24
            · exact ok_root_7_3_7_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1039)
            · exact ok_root_7_3_7_b26
            · exact ok_root_7_3_7_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1108)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1042)
            · exact ok_root_7_3_7_b28
            · exact ok_root_7_3_7_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1109)
            · exact ok_root_7_3_7_b30
            · exact ok_root_7_3_7_b31

theorem ok_root_7_3_8 : run_root_7_3 T5_8 suffix1114 = some suffix1160 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_8 ([0, 40540852999657178, 160153096259892530, 1704298379631783942, 7310845574714366, 0, 9, 312457534705233990, 1920331068510027782, 6670474506940750, 9, 9, 1, 781676286445621254, 9, 9, 2190133561010638854, 402362495764787462, 9, 9, 2514761929536159750, 9, 1172996537810587654, 9, 9, 0, 21, 7205473039512802, 7425813115618810, 6827729952782130, 5, 7205387056174570, 21, 21, 1325086267351757742, 0, 2459764564149399558, 1131395466999624438, 2739484411038904326, 1514539501437841438, 9, 3080926580331540486, 5, 0, 5, 42811048595404466] ++ tail) = some tail from by
      intro tail
      rfl) suffix1160
  | decide +kernel

theorem ok_root_7_3_9 : run_root_7_3 T5_9 suffix1160 = some suffix1161 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_9 ([5487876170700154] ++ tail) = some tail from by
      intro tail
      rfl) suffix1161
  | decide +kernel

theorem ok_root_7_3_10 : run_root_7_3 T5_10 suffix1161 = some suffix1161 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1161
  | decide +kernel

theorem ok_root_7_3_11 : run_root_7_3 T5_11 suffix1161 = some suffix1161 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1161
  | decide +kernel

theorem ok_root_7_3 : run_root_7 T4_3 suffix153 = some suffix1161 := by
  have h12 : allH [] run_root_7_3 suffix1161 = some suffix1161 := rfl
  have h11 := prepend (f := run_root_7_3) ok_root_7_3_11 h12
  have h10 := prepend (f := run_root_7_3) ok_root_7_3_10 h11
  have h9 := prepend (f := run_root_7_3) ok_root_7_3_9 h10
  have h8 := prepend (f := run_root_7_3) ok_root_7_3_8 h9
  have h7 := prepend (f := run_root_7_3) ok_root_7_3_7 h8
  have h6 := prepend (f := run_root_7_3) ok_root_7_3_6 h7
  have h5 := prepend (f := run_root_7_3) ok_root_7_3_5 h6
  have h4 := prepend (f := run_root_7_3) ok_root_7_3_4 h5
  have h3 := prepend (f := run_root_7_3) ok_root_7_3_3 h4
  have h2 := prepend (f := run_root_7_3) ok_root_7_3_2 h3
  have h1 := prepend (f := run_root_7_3) ok_root_7_3_1 h2
  have h0 := prepend (f := run_root_7_3) ok_root_7_3_0 h1
  exact h0

theorem ok_root_7_4 : run_root_7 T4_4 suffix1161 = some suffix1168 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_4 ([1345841820768122834, 0, 899270452101249106, 61592272281532226, 8053826460276314, 0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1168
  | decide +kernel

theorem ok_root_7_5 : run_root_7 T4_5 suffix1168 = some suffix1168 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1168
  | decide +kernel

theorem ok_root_7_6 : run_root_7 T4_6 suffix1168 = some suffix1168 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1168
  | decide +kernel

theorem ok_root_7_7 : run_root_7 T4_7 suffix1168 = some suffix1168 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1168
  | decide +kernel

theorem ok_root_7_8 : run_root_7 T4_8 suffix1168 = some suffix1168 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1168
  | decide +kernel

theorem ok_root_7_9 : run_root_7 T4_9 suffix1168 = some suffix1168 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1168
  | decide +kernel

theorem ok_root_7_10 : run_root_7 T4_10 suffix1168 = some suffix1168 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1168
  | decide +kernel

theorem ok_root_7_11 : run_root_7 T4_11 suffix1168 = some suffix1168 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1168
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix67 = some suffix1168 := by
  have h12 : allH [] run_root_7 suffix1168 = some suffix1168 := rfl
  have h11 := prepend (f := run_root_7) ok_root_7_11 h12
  have h10 := prepend (f := run_root_7) ok_root_7_10 h11
  have h9 := prepend (f := run_root_7) ok_root_7_9 h10
  have h8 := prepend (f := run_root_7) ok_root_7_8 h9
  have h7 := prepend (f := run_root_7) ok_root_7_7 h8
  have h6 := prepend (f := run_root_7) ok_root_7_6 h7
  have h5 := prepend (f := run_root_7) ok_root_7_5 h6
  have h4 := prepend (f := run_root_7) ok_root_7_4 h5
  have h3 := prepend (f := run_root_7) ok_root_7_3 h4
  have h2 := prepend (f := run_root_7) ok_root_7_2 h3
  have h1 := prepend (f := run_root_7) ok_root_7_1 h2
  have h0 := prepend (f := run_root_7) ok_root_7_0 h1
  exact h0

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_5.v).add T2_8.v).add T3_8.v).add v.v) T1_5 T2_8 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix1168 = some suffix1168 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1168
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix1168 = some suffix1169 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([3932636429751223934] ++ tail) = some tail from by
      intro tail
      rfl) suffix1169
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix1169 = some suffix1297 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([0, 9, 9, 9, 0, 0, 1, 9, 2938241507111940102, 9, 1, 9, 0, 2712771263900987398, 2947222194137083910, 2775821590308306950, 3181356504081604614, 0, 1, 0, 1, 1, 1, 1, 1, 1, 2965192578182135814, 1, 2983347881549299718, 1, 1, 1, 1, 1, 1, 2038613302117225562, 4594572369056973350, 0, 2847597743369064454, 3055062277350969350, 2910630511924916230, 3037223933594234886, 2856745783316836358, 3198852018482917382, 3163025655847161862, 3009467991255846918, 2893645400143556806, 0, 9, 9, 2928574927591665670, 3361104909702955014, 0, 1, 9, 9, 0, 1, 3289108785262223366, 3208413260003917830, 3082022285636198406, 1, 3343240044665790470, 3235575749623603206, 3082163173255380998, 1, 1, 1, 3217332490107322374, 1, 3464969175957987334, 1, 3262500590800420870, 3352255760480571398, 3243773674514444294, 3370437447630688262, 3225935339330875398, 3465065524683083782, 3379136612585644038, 3590770966955466758, 3528265633092313094, 3415323910809182214, 3752909589950480390, 9, 0, 9, 3091337721338904582, 3582177295666028550, 9, 3334725546568736774, 9, 3226102688059101190, 9, 9, 3707996678765731846, 9, 3474046863671074822, 9, 9, 9, 0, 0, 2820796022805733382, 1, 3010316763253637126, 2550118335945125894, 3724968852751745030, 0, 2964541809292673030, 2919655518256308230, 3406008964765786118, 3126926375176044550, 3000276066438422534, 3473659844947755014, 3145081695731449862, 2928368255047745542, 3108274616187129862, 3333595017417531398, 3635327756824887302, 3324763920193642502, 3188715153733312518, 0, 3154273904804216838, 3027359639624880134, 3725531905264164870, 3333942935009566726, 3071745189541978118, 3334180901438930950] ++ tail) = some tail from by
      intro tail
      rfl) suffix1297
  | decide +kernel

noncomputable def run_root_8_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_5.v).add T2_8.v).add T3_8.v).add T4_3.v).add v.v) T1_5 T2_8 T3_8 T4_3 v

theorem ok_root_8_3_0 : run_root_8_3 T5_0 suffix1297 = some suffix1297 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1297
  | decide +kernel

theorem ok_root_8_3_1 : run_root_8_3 T5_1 suffix1297 = some suffix1297 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1297
  | decide +kernel

theorem ok_root_8_3_2 : run_root_8_3 T5_2 suffix1297 = some suffix1297 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1297
  | decide +kernel

theorem ok_root_8_3_3 : run_root_8_3 T5_3 suffix1297 = some suffix1297 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1297
  | decide +kernel

theorem ok_root_8_3_4 : run_root_8_3 T5_4 suffix1297 = some suffix1297 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1297
  | decide +kernel

theorem ok_root_8_3_5 : run_root_8_3 T5_5 suffix1297 = some suffix1297 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1297
  | decide +kernel

theorem ok_root_8_3_6 : run_root_8_3 T5_6 suffix1297 = some suffix1311 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_6 ([0, 0, 9, 9, 2182356866895845794, 0, 9, 9, 9, 9, 5, 2119420709652748810, 2272481575871584842, 1993372499076176474] ++ tail) = some tail from by
      intro tail
      rfl) suffix1311
  | decide +kernel

theorem ok_root_8_3_7_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.l.v).add T4_3.l.v).add T5_7.l.v) T1_5.l T2_8.l T3_8.l T4_3.l T5_7.l suffix1312 = some suffix1336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.l.v).add T4_3.l.v).add T5_7.l.v) T1_5.l T2_8.l T3_8.l T4_3.l T5_7.l ([0, 9, 1984156010528371166, 9, 926240363457247098, 9, 2723071667428012038, 9, 1732622002289202698, 9, 2263009240710902534, 9, 1425752516255020946, 9, 2047162132755116806, 9, 1151305798048012218, 9, 2866825859157717222, 9, 2020508987215918730, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1336
  | decide +kernel

theorem ok_root_8_3_7_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.l.v).add T4_3.l.v).add T5_7.r.v) T1_5.l T2_8.l T3_8.l T4_3.l T5_7.r suffix1336 = some suffix1385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.l.v).add T4_3.l.v).add T5_7.r.v) T1_5.l T2_8.l T3_8.l T4_3.l T5_7.r ([0, 1263105365839442014, 7145667176609426, 2137137507164508166, 1596345007410958342, 322969502838944686, 21, 1794160153394672054, 754338207025329842, 1470261877425566158, 340350294846076706, 2397976660474040326, 1938196211814707206, 0, 925810201720779558, 6214085791642630, 7672393178069938, 467336418535867474, 21, 21, 2092910801407791294, 583229343572553758, 188708880035502962, 7417504933489218, 1661273812293567134, 539028975950005086, 36026967453739962, 21, 5, 5, 5, 5, 1452678117431702578, 6152581306872806, 7777799687109678, 21, 2677436442015167342, 1802999759091266222, 1354089501030349402, 5, 2380894358673748782, 916530667653689622, 926885733832645370, 7505353725098730, 357933694540837946, 2200170480935809030, 1596248473256579078, 791141325800994186, 7084159486563730] ++ tail) = some tail from by
      intro tail
      rfl) suffix1385
  | decide +kernel

theorem ok_root_8_3_7_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.l.v).add T4_3.r.v).add T5_7.l.v) T1_5.l T2_8.l T3_8.l T4_3.r T5_7.l suffix1385 = some suffix1396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.l.v).add T4_3.r.v).add T5_7.l.v) T1_5.l T2_8.l T3_8.l T4_3.r T5_7.l ([0, 9, 151884517802506914, 917720548501051826, 1669280511802554962, 782045143237655114, 9, 512022851314776666, 9, 1372253973909453242, 1273236603866323418] ++ tail) = some tail from by
      intro tail
      rfl) suffix1396
  | decide +kernel

theorem ok_root_8_3_7_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.l.v).add T4_3.r.v).add T5_7.r.v) T1_5.l T2_8.l T3_8.l T4_3.r T5_7.r suffix1396 = some suffix1401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.l.v).add T4_3.r.v).add T5_7.r.v) T1_5.l T2_8.l T3_8.l T4_3.r T5_7.r ([0, 21, 21, 322774713153616162, 7786922373962186] ++ tail) = some tail from by
      intro tail
      rfl) suffix1401
  | decide +kernel

theorem ok_root_8_3_7_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.r.v).add T4_3.l.v).add T5_7.l.v) T1_5.l T2_8.l T3_8.r T4_3.l T5_7.l suffix1401 = some suffix1402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.r.v).add T4_3.l.v).add T5_7.l.v) T1_5.l T2_8.l T3_8.r T4_3.l T5_7.l ([1067352837280617502] ++ tail) = some tail from by
      intro tail
      rfl) suffix1402
  | decide +kernel

theorem ok_root_8_3_7_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.r.v).add T4_3.l.v).add T5_7.r.v) T1_5.l T2_8.l T3_8.r T4_3.l T5_7.r suffix1402 = some suffix1403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.r.v).add T4_3.l.v).add T5_7.r.v) T1_5.l T2_8.l T3_8.r T4_3.l T5_7.r ([754787091115668618] ++ tail) = some tail from by
      intro tail
      rfl) suffix1403
  | decide +kernel

theorem ok_root_8_3_7_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.r.v).add T4_3.r.v).add T5_7.l.v) T1_5.l T2_8.l T3_8.r T4_3.r T5_7.l suffix1403 = some suffix1403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.r.v).add T4_3.r.v).add T5_7.l.v) T1_5.l T2_8.l T3_8.r T4_3.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1403
  | decide +kernel

theorem ok_root_8_3_7_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.r.v).add T4_3.r.v).add T5_7.r.v) T1_5.l T2_8.l T3_8.r T4_3.r T5_7.r suffix1403 = some suffix1403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.r.v).add T4_3.r.v).add T5_7.r.v) T1_5.l T2_8.l T3_8.r T4_3.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1403
  | decide +kernel

theorem ok_root_8_3_7_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.l.v).add T4_3.l.v).add T5_7.l.v) T1_5.l T2_8.r T3_8.l T4_3.l T5_7.l suffix1403 = some suffix1412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.l.v).add T4_3.l.v).add T5_7.l.v) T1_5.l T2_8.r T3_8.l T4_3.l T5_7.l ([0, 1, 2345520423908029382, 3272378301061558278, 2552241400342828274, 9, 9, 1, 3174296348639597022] ++ tail) = some tail from by
      intro tail
      rfl) suffix1412
  | decide +kernel

theorem ok_root_8_3_7_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.l.v).add T4_3.l.v).add T5_7.r.v) T1_5.l T2_8.r T3_8.l T4_3.l T5_7.r suffix1412 = some suffix1668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.l.v).add T4_3.l.v).add T5_7.r.v) T1_5.l T2_8.r T3_8.l T4_3.l T5_7.r ([0, 2623719459078807558, 2200108506087587846, 1125239015608020998, 7761588571582574, 1, 1, 2111421231842140166, 1219383300463198214, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3699542967207424006, 3298362167378534406, 1, 1, 1, 3181620734135508998, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 2631838713246040070, 2145063166502412294, 2425069358223933446, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2901667379202121734, 2459888246313615366, 1, 2730900364150218758, 2190046497711054854, 1, 1, 3172208627434602502, 2811577811975471110, 1, 1, 3055449593465905158, 2622778823458201606, 0, 3047976945262579718, 1957327885323722758, 1355272927350864210, 8169398610213210, 2616150835828474318, 1453809455658467566, 1143912243833219538, 8565781065435666, 3547937724691210246, 1335, 2139110171177101202, 756602630145053750, 1, 2399749665736916998, 711566981297178746, 3398434422616224166, 1335, 2012023776811628858, 845068480628652346, 3047681906753950374, 2155600634508161030, 1760174672759183746, 8397907232791162, 4024812813707702302, 1335, 2615752254274869218, 1335, 3556812793219912126, 1335, 2345800816552568914, 945753250520643722, 0, 745121256355766278, 5976695788651118, 7215332962371874, 520777083859550910, 21, 21, 1335, 744998008690982918, 8385496328541298, 7074673353558122, 1318389206658588782, 403551552877781622, 8222854677670122, 1496359603607130118, 103784740791750750, 6695813618645338, 21, 700120624281137158, 6003075108782942, 7294420129597938, 1335, 1361212067519229958, 1335, 6555240072525946, 1335, 519835902741602318, 8438319804245246, 7144973093071194, 2767843618729259014, 0, 1, 2524148592665550854, 1, 1, 2379998289389723654, 1, 1372822636169499246, 0, 1143140247128568630, 583880254664311598, 21, 21, 1426567956080124150, 403613125130601294, 8354692515850706, 21, 1219771809001489270, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1751897550386431282, 1, 1, 1, 1, 1335, 3165498997191792242, 2373014859521455394, 1, 3399024354425085958, 1977077393632568978, 1, 1, 3184040689624814334, 1, 2643609992747738394, 0, 1, 1731725598648279046, 8899449785328850, 7531993061517026, 1, 1133574497019977774, 234185688232503098, 7976590547183698, 1, 1, 1310544977283039974, 8345460294927370, 1, 1, 1211466523861960090, 8768290663773834, 1335, 1335, 1335, 7711870302909442, 1335, 1339, 1335, 8244716267795586, 1, 1339, 1796931980156113166, 7873542544093926, 1, 1339, 1335, 409825361172804338, 1, 1615996217195848106, 2319009240585523206, 0, 1, 1, 1, 1, 2309519395540959238, 1160692851358728494, 441351090107590754, 8073269925521746, 1949733180442169782, 980957884311983046, 1, 1, 1355581582568900298, 8917720717162498, 1, 1, 117092433204148522] ++ tail) = some tail from by
      intro tail
      rfl) suffix1668
  | decide +kernel

theorem ok_root_8_3_7_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.l.v).add T4_3.r.v).add T5_7.l.v) T1_5.l T2_8.r T3_8.l T4_3.r T5_7.l suffix1668 = some suffix1670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.l.v).add T4_3.r.v).add T5_7.l.v) T1_5.l T2_8.r T3_8.l T4_3.r T5_7.l ([0, 1867909125606406354] ++ tail) = some tail from by
      intro tail
      rfl) suffix1670
  | decide +kernel

theorem ok_root_8_3_7_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.l.v).add T4_3.r.v).add T5_7.r.v) T1_5.l T2_8.r T3_8.l T4_3.r T5_7.r suffix1670 = some suffix1683 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.l.v).add T4_3.r.v).add T5_7.r.v) T1_5.l T2_8.r T3_8.l T4_3.r T5_7.r ([0, 8485911779563426, 21, 8257120623879746, 665571197060118506, 7540238288639906, 8212206223022882, 80640278850959666, 21, 1008714718942066114, 8238866829235690, 8018667974420938, 8389078494578642] ++ tail) = some tail from by
      intro tail
      rfl) suffix1683
  | decide +kernel

theorem ok_root_8_3_7_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.r.v).add T4_3.l.v).add T5_7.l.v) T1_5.l T2_8.r T3_8.r T4_3.l T5_7.l suffix1683 = some suffix1683 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.r.v).add T4_3.l.v).add T5_7.l.v) T1_5.l T2_8.r T3_8.r T4_3.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1683
  | decide +kernel

theorem ok_root_8_3_7_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.r.v).add T4_3.l.v).add T5_7.r.v) T1_5.l T2_8.r T3_8.r T4_3.l T5_7.r suffix1683 = some suffix1684 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.r.v).add T4_3.l.v).add T5_7.r.v) T1_5.l T2_8.r T3_8.r T4_3.l T5_7.r ([941252211480294398] ++ tail) = some tail from by
      intro tail
      rfl) suffix1684
  | decide +kernel

theorem ok_root_8_3_7_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.r.v).add T4_3.r.v).add T5_7.l.v) T1_5.l T2_8.r T3_8.r T4_3.r T5_7.l suffix1684 = some suffix1684 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.r.v).add T4_3.r.v).add T5_7.l.v) T1_5.l T2_8.r T3_8.r T4_3.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1684
  | decide +kernel

theorem ok_root_8_3_7_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.r.v).add T4_3.r.v).add T5_7.r.v) T1_5.l T2_8.r T3_8.r T4_3.r T5_7.r suffix1684 = some suffix1684 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.r.v).add T4_3.r.v).add T5_7.r.v) T1_5.l T2_8.r T3_8.r T4_3.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1684
  | decide +kernel

theorem ok_root_8_3_7_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.l.v).add T4_3.l.v).add T5_7.l.v) T1_5.r T2_8.l T3_8.l T4_3.l T5_7.l suffix1684 = some suffix1716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.l.v).add T4_3.l.v).add T5_7.l.v) T1_5.r T2_8.l T3_8.l T4_3.l T5_7.l ([0, 9, 2433881843255210982, 2200397550605424866, 5, 9, 2245029863264089070, 9, 1506799597069006826, 9, 2920578414391849622, 9, 2227419199909590866, 9, 9, 9, 2065439335883929514, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 9, 9, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1716
  | decide +kernel

theorem ok_root_8_3_7_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.l.v).add T4_3.l.v).add T5_7.r.v) T1_5.r T2_8.l T3_8.l T4_3.l T5_7.r suffix1716 = some suffix1774 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.l.v).add T4_3.l.v).add T5_7.r.v) T1_5.r T2_8.l T3_8.l T4_3.l T5_7.r ([0, 2100114360650166974, 5, 681532928613676794, 1857263161267188454, 943498058388207450, 2604790189024866486, 2216917933957812230, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2776550663310537842, 2019304258817487854, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1060081450478466386, 2415973483411403006, 1920023680671281198, 1407667809466447466, 646137552977262074, 5, 5, 5, 5, 5, 5, 5, 5, 2550808428284998350, 2207945798312784438, 5, 1190729725119559434] ++ tail) = some tail from by
      intro tail
      rfl) suffix1774
  | decide +kernel

theorem ok_root_8_3_7_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.l.v).add T4_3.r.v).add T5_7.l.v) T1_5.r T2_8.l T3_8.l T4_3.r T5_7.l suffix1774 = some suffix1792 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.l.v).add T4_3.r.v).add T5_7.l.v) T1_5.r T2_8.l T3_8.l T4_3.r T5_7.l ([0, 1813298736696842882, 5, 5, 1642267632822065722, 953129092356504114, 9, 1678269809633950250, 1183128516498029522, 9, 1561255650447309314, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1792
  | decide +kernel

theorem ok_root_8_3_7_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.l.v).add T4_3.r.v).add T5_7.r.v) T1_5.r T2_8.l T3_8.l T4_3.r T5_7.r suffix1792 = some suffix1807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.l.v).add T4_3.r.v).add T5_7.r.v) T1_5.r T2_8.l T3_8.l T4_3.r T5_7.r ([0, 5, 21, 925913740648380810, 105907023371041082, 358794001165319042, 664942731331631570, 21, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1807
  | decide +kernel

theorem ok_root_8_3_7_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.r.v).add T4_3.l.v).add T5_7.l.v) T1_5.r T2_8.l T3_8.r T4_3.l T5_7.l suffix1807 = some suffix1825 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.r.v).add T4_3.l.v).add T5_7.l.v) T1_5.r T2_8.l T3_8.r T4_3.l T5_7.l ([0, 9, 9, 9, 1263825239624644626, 9, 9, 9, 5, 5, 5, 5, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1825
  | decide +kernel

theorem ok_root_8_3_7_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.r.v).add T4_3.l.v).add T5_7.r.v) T1_5.r T2_8.l T3_8.r T4_3.l T5_7.r suffix1825 = some suffix1840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.r.v).add T4_3.l.v).add T5_7.r.v) T1_5.r T2_8.l T3_8.r T4_3.l T5_7.r ([0, 619529276336633802, 2173131204432228758, 1497081465807040742, 1088229101036107554, 124124856575850258, 5, 5, 2334961247222494070, 1884065002734744326, 1488723651736893410, 835314936128206794, 9, 1236768483232905370, 430334145789425874] ++ tail) = some tail from by
      intro tail
      rfl) suffix1840
  | decide +kernel

theorem ok_root_8_3_7_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.r.v).add T4_3.r.v).add T5_7.l.v) T1_5.r T2_8.l T3_8.r T4_3.r T5_7.l suffix1840 = some suffix1841 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.r.v).add T4_3.r.v).add T5_7.l.v) T1_5.r T2_8.l T3_8.r T4_3.r T5_7.l ([1524892911131114066] ++ tail) = some tail from by
      intro tail
      rfl) suffix1841
  | decide +kernel

theorem ok_root_8_3_7_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.r.v).add T4_3.r.v).add T5_7.r.v) T1_5.r T2_8.l T3_8.r T4_3.r T5_7.r suffix1841 = some suffix1842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.r.v).add T4_3.r.v).add T5_7.r.v) T1_5.r T2_8.l T3_8.r T4_3.r T5_7.r ([601620018710444210] ++ tail) = some tail from by
      intro tail
      rfl) suffix1842
  | decide +kernel

theorem ok_root_8_3_7_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_8.l.v).add T4_3.l.v).add T5_7.l.v) T1_5.r T2_8.r T3_8.l T4_3.l T5_7.l suffix1842 = some suffix1857 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_8.l.v).add T4_3.l.v).add T5_7.l.v) T1_5.r T2_8.r T3_8.l T4_3.l T5_7.l ([0, 3452310947627004022, 2678051601012012602, 9, 9, 1, 3209906927513236514, 9, 9, 3416035490661397182, 2776919394523871138, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1857
  | decide +kernel

theorem ok_root_8_3_7_b25_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_8.r.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_7.r.l.v) T1_5.r.l T2_8.r.l T3_8.l.l T4_3.l.l T5_7.r.l suffix1858 = some suffix1891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_8.r.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_7.r.l.v) T1_5.r.l T2_8.r.l T3_8.l.l T4_3.l.l T5_7.r.l ([0, 1, 1, 3960434768238718982, 3545699223460065286, 1, 1, 3870714911209656326, 3442468559000883206, 1, 1, 1, 3726159721790672902, 1, 1, 1, 3654419061761073158, 5, 5, 5, 5, 9, 3716889009145876486, 5, 5, 1, 1, 5, 5, 1, 1, 4321030420767100934, 3915310879942881286] ++ tail) = some tail from by
      intro tail
      rfl) suffix1891
  | decide +kernel

theorem ok_root_8_3_7_b25_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_8.r.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_7.r.r.v) T1_5.r.l T2_8.r.l T3_8.l.l T4_3.l.l T5_7.r.r suffix1891 = some suffix1923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_8.r.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_7.r.r.v) T1_5.r.l T2_8.r.l T3_8.l.l T4_3.l.l T5_7.r.r ([0, 3423908855026728966, 3225438343599677446, 3162484460758634502, 2747652163155415046, 3361087326048198662, 3135604034458312710, 3009718611371708422, 2513825965825658886, 1, 3378837700335157254, 3397045311958568966, 3054362928631394310, 1, 3307008980716961798, 3289284659634880518, 2883565097189187590, 5, 5, 5, 3509428894995369990, 3306406431249461254, 3297504496904196102, 2828523493698220038, 3698610607980900358, 3527152893921693702, 5, 5, 3653794677107113990, 3464340161036197894, 3545611314170040326, 3162326208485912582] ++ tail) = some tail from by
      intro tail
      rfl) suffix1923
  | decide +kernel

theorem ok_root_8_3_7_b25_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_8.r.l.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_7.r.l.v) T1_5.r.l T2_8.r.l T3_8.l.l T4_3.l.r T5_7.r.l suffix1923 = some suffix1956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_8.r.l.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_7.r.l.v) T1_5.r.l T2_8.r.l T3_8.l.l T4_3.l.r T5_7.r.l ([0, 5, 5, 5, 5, 3335357493390742406, 1016110111283737550, 2227989983883180410, 1209842397672896994, 3889106166902420118, 1335, 2903362179652646994, 2245379487204112394, 3718418410975638230, 1343, 2687537358407506058, 1858852976945264810, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3808094106916221950, 3406772664180667198, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1956
  | decide +kernel

theorem ok_root_8_3_7_b25_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_8.r.l.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_7.r.r.v) T1_5.r.l T2_8.r.l T3_8.l.l T4_3.l.r T5_7.r.r suffix1956 = some suffix1989 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_8.r.l.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_7.r.r.v) T1_5.r.l T2_8.r.l T3_8.l.l T4_3.l.r T5_7.r.r ([0, 5, 5, 5, 5, 100952117191111838, 383227518611616374, 6766001437653626, 6335414674725450, 1335, 1982153927440724294, 5, 5, 1339, 1234935476016451590, 1343, 6625462381115834, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1343, 1343, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1989
  | decide +kernel

theorem ok_root_8_3_7_b25_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_8.r.l.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_7.r.l.v) T1_5.r.l T2_8.r.l T3_8.l.r T4_3.l.l T5_7.r.l suffix1989 = some suffix1990 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_8.r.l.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_7.r.l.v) T1_5.r.l T2_8.r.l T3_8.l.r T4_3.l.l T5_7.r.l ([2947697173493026822] ++ tail) = some tail from by
      intro tail
      rfl) suffix1990
  | decide +kernel

theorem ok_root_8_3_7_b25_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_8.r.l.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_7.r.r.v) T1_5.r.l T2_8.r.l T3_8.l.r T4_3.l.l T5_7.r.r suffix1990 = some suffix2017 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_8.r.l.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_7.r.r.v) T1_5.r.l T2_8.r.l T3_8.l.r T4_3.l.l T5_7.r.r ([0, 3289267406801223686, 2829953193099403270, 2225996224122257414, 2623201404384608262, 1, 3235189087256526854, 3172543217801928710, 2685794110918819846, 1, 3028806605130104838, 2443031177550872582, 3451124159766986758, 3198575315759505414, 3126750637236555782, 2576726895453663238, 3370305837324763142, 2947020403277664262, 2261915146910732294, 3599980347358167046, 3388012252696887302, 3433382255130693638, 2973549180027465734, 3546166030494121990, 3307202752134217734, 3307651214760304646, 2766797399894228998] ++ tail) = some tail from by
      intro tail
      rfl) suffix2017
  | decide +kernel

theorem ok_root_8_3_7_b25_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_8.r.l.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_7.r.l.v) T1_5.r.l T2_8.r.l T3_8.l.r T4_3.l.r T5_7.r.l suffix2017 = some suffix2049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_8.r.l.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_7.r.l.v) T1_5.r.l T2_8.r.l T3_8.l.r T4_3.l.r T5_7.r.l ([0, 9, 2389822740983910686, 9, 458652092894878490, 9, 1985075245030093534, 9, 287929307541560146, 9, 3182807771229081750, 9, 1490169749810026834, 9, 9, 1274287805700950450, 9, 2767394007985157118, 5, 5, 9, 2515755824962139126, 9, 1151801712151624402, 9, 3407292028118102670, 9, 2083901033771170170, 9, 9, 9, 1859025071653656994] ++ tail) = some tail from by
      intro tail
      rfl) suffix2049
  | decide +kernel

theorem ok_root_8_3_7_b25_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_8.r.l.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_7.r.r.v) T1_5.r.l T2_8.r.l T3_8.l.r T4_3.l.r T5_7.r.r suffix2049 = some suffix2080 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_8.r.l.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_7.r.r.v) T1_5.r.l T2_8.r.l T3_8.l.r T4_3.l.r T5_7.r.r ([0, 736167012589269110, 5994201224315986, 7355846274042570, 592940229722817390, 21, 21, 1343, 1339, 8107688394332746, 7197620441647698, 1525779088384803126, 349613909522367486, 8477665365609146, 21, 1920066797655028718, 743822930365904026, 5, 5, 1290179318772659054, 5958852998067554, 7417194966653882, 21, 1343, 1343, 237496664808486482, 6678023671094034, 2200557387973128366, 285657516664869366, 8274478144232402, 7241428638640970] ++ tail) = some tail from by
      intro tail
      rfl) suffix2080
  | decide +kernel

theorem ok_root_8_3_7_b25_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_8.r.r.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_7.r.l.v) T1_5.r.l T2_8.r.r T3_8.l.l T4_3.l.l T5_7.r.l suffix2080 = some suffix2109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_8.r.r.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_7.r.l.v) T1_5.r.l T2_8.r.r T3_8.l.l T4_3.l.l T5_7.r.l ([0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4095428073283366918, 1, 1, 1, 4041684219543687174, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2109
  | decide +kernel

theorem ok_root_8_3_7_b25_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_8.r.r.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_7.r.r.v) T1_5.r.l T2_8.r.r T3_8.l.l T4_3.l.l T5_7.r.r suffix2109 = some suffix2142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_8.r.r.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_7.r.r.v) T1_5.r.l T2_8.r.r T3_8.l.l T4_3.l.l T5_7.r.r ([0, 1, 1, 3563977419221049350, 3279916571986673670, 1, 1, 3492219158457393158, 3163139928652095494, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3644519059920224262, 3806837272560947206, 3518198076138729478, 1, 3590691540351868934, 3726089396096749574, 3405929417542848518, 1, 1, 1, 3671667745842442246, 1, 1, 1, 3581903891252264966] ++ tail) = some tail from by
      intro tail
      rfl) suffix2142
  | decide +kernel

theorem ok_root_8_3_7_b25_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_8.r.r.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_7.r.l.v) T1_5.r.l T2_8.r.r T3_8.l.l T4_3.l.r T5_7.r.l suffix2142 = some suffix2170 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_8.r.r.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_7.r.l.v) T1_5.r.l T2_8.r.r T3_8.l.l T4_3.l.r T5_7.r.l ([0, 4429854540883292414, 3978967199996882950, 3372052847951607618, 2768157297124308682, 4114972535256707534, 3853438671423770630, 3084065051459876762, 2561972606546736906, 1, 1, 3308967054937093466, 1, 1, 3310079871391954202, 4114188888904299366, 3816485374637634206, 5, 5, 4150605018463851302, 3943017464236863950, 3263817223868577834, 2831216547685464058, 4267108940967309638, 3299344129317631706, 1, 4537826591589249030, 3335979907602708186] ++ tail) = some tail from by
      intro tail
      rfl) suffix2170
  | decide +kernel

theorem ok_root_8_3_7_b25_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_8.r.r.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_7.r.r.v) T1_5.r.l T2_8.r.r T3_8.l.l T4_3.l.r T5_7.r.r suffix2170 = some suffix2203 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_8.r.r.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_7.r.r.v) T1_5.r.l T2_8.r.r T3_8.l.l T4_3.l.r T5_7.r.r ([0, 1335, 1339, 1335, 538313418587763998, 1339, 1339, 1335, 1335, 1347, 1339, 2057639261128790734, 994033616818270922, 1339, 1339, 1335, 1335, 5, 5, 5, 5, 1343, 1339, 1343, 1339, 3906302272585330870, 3396810858762858662, 2794510100671231674, 2091412204141147930, 1343, 1339, 2215234461257970650, 1339] ++ tail) = some tail from by
      intro tail
      rfl) suffix2203
  | decide +kernel

theorem ok_root_8_3_7_b25_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_8.r.r.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_7.r.l.v) T1_5.r.l T2_8.r.r T3_8.l.r T4_3.l.l T5_7.r.l suffix2203 = some suffix2204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_8.r.r.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_7.r.l.v) T1_5.r.l T2_8.r.r T3_8.l.r T4_3.l.l T5_7.r.l ([3263168800957198342] ++ tail) = some tail from by
      intro tail
      rfl) suffix2204
  | decide +kernel

theorem ok_root_8_3_7_b25_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_8.r.r.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_7.r.r.v) T1_5.r.l T2_8.r.r T3_8.l.r T4_3.l.l T5_7.r.r suffix2204 = some suffix2237 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_8.r.r.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_7.r.r.v) T1_5.r.l T2_8.r.r T3_8.l.r T4_3.l.l T5_7.r.r ([0, 1, 1, 1, 3028384118433095686, 1, 1, 1, 2857643543191396358, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3536877219217989638, 3654348744657084422, 3280180776455168006, 1, 3483080520326520838, 3564620095855108102, 1351, 1, 1, 3807708480470179846, 1351, 1, 1, 1, 1351] ++ tail) = some tail from by
      intro tail
      rfl) suffix2237
  | decide +kernel

theorem ok_root_8_3_7_b25_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_8.r.r.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_7.r.l.v) T1_5.r.l T2_8.r.r T3_8.l.r T4_3.l.r T5_7.r.l suffix2237 = some suffix2238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_8.r.r.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_7.r.l.v) T1_5.r.l T2_8.r.r T3_8.l.r T4_3.l.r T5_7.r.l ([2651685612892975574] ++ tail) = some tail from by
      intro tail
      rfl) suffix2238
  | decide +kernel

theorem ok_root_8_3_7_b25_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_8.r.r.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_7.r.r.v) T1_5.r.l T2_8.r.r T3_8.l.r T4_3.l.r T5_7.r.r suffix2238 = some suffix2271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_8.r.r.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_7.r.r.v) T1_5.r.l T2_8.r.r T3_8.l.r T4_3.l.r T5_7.r.r ([0, 1339, 1339, 1339, 1339, 2489883325034848262, 1160798403862938086, 639509241066916202, 8143492196461130, 1339, 1339, 1339, 1339, 3102398798964056070, 2021447589975588870, 1508703771706443722, 63048687585192290, 1343, 1339, 1343, 1339, 1343, 1343, 945577044957723170, 1343, 1343, 1339, 1343, 1339, 1351, 1351, 1887005117340682298, 1351] ++ tail) = some tail from by
      intro tail
      rfl) suffix2271
  | decide +kernel

theorem ok_root_8_3_7_b25_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_8.r.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_7.r.l.v) T1_5.r.r T2_8.r.l T3_8.l.l T4_3.l.l T5_7.r.l suffix2271 = some suffix2272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_8.r.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_7.r.l.v) T1_5.r.r T2_8.r.l T3_8.l.l T4_3.l.l T5_7.r.l ([3235284911141154974] ++ tail) = some tail from by
      intro tail
      rfl) suffix2272
  | decide +kernel

theorem ok_root_8_3_7_b25_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_8.r.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_7.r.r.v) T1_5.r.r T2_8.r.l T3_8.l.l T4_3.l.l T5_7.r.r suffix2272 = some suffix2273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_8.r.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_7.r.r.v) T1_5.r.r T2_8.r.l T3_8.l.l T4_3.l.l T5_7.r.r ([2928402704092778502] ++ tail) = some tail from by
      intro tail
      rfl) suffix2273
  | decide +kernel

theorem ok_root_8_3_7_b25_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_8.r.l.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_7.r.l.v) T1_5.r.r T2_8.r.l T3_8.l.l T4_3.l.r T5_7.r.l suffix2273 = some suffix2274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_8.r.l.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_7.r.l.v) T1_5.r.r T2_8.r.l T3_8.l.l T4_3.l.r T5_7.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2274
  | decide +kernel

theorem ok_root_8_3_7_b25_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_8.r.l.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_7.r.r.v) T1_5.r.r T2_8.r.l T3_8.l.l T4_3.l.r T5_7.r.r suffix2274 = some suffix2275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_8.r.l.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_7.r.r.v) T1_5.r.r T2_8.r.l T3_8.l.l T4_3.l.r T5_7.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2275
  | decide +kernel

theorem ok_root_8_3_7_b25_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_8.r.l.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_7.r.l.v) T1_5.r.r T2_8.r.l T3_8.l.r T4_3.l.l T5_7.r.l suffix2275 = some suffix2276 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_8.r.l.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_7.r.l.v) T1_5.r.r T2_8.r.l T3_8.l.r T4_3.l.l T5_7.r.l ([3091504240313495830] ++ tail) = some tail from by
      intro tail
      rfl) suffix2276
  | decide +kernel

theorem ok_root_8_3_7_b25_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_8.r.l.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_7.r.r.v) T1_5.r.r T2_8.r.l T3_8.l.r T4_3.l.l T5_7.r.r suffix2276 = some suffix2308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_8.r.l.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_7.r.r.v) T1_5.r.r T2_8.r.l T3_8.l.r T4_3.l.l T5_7.r.r ([0, 3617444934228119558, 3387330529793953798, 5, 5, 3545655788354752518, 3270518611867938822, 3270786651357270022, 2630550248342024198, 3770844295258550278, 3563305046344044550, 3734692094946316294, 3297240691473395718, 3717047566252048390, 3482508722707521542, 3608987438505545734, 3090506473385996294, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3932912308798763014, 3707270726273093638, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2308
  | decide +kernel

theorem ok_root_8_3_7_b25_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_8.r.l.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_7.r.l.v) T1_5.r.r T2_8.r.l T3_8.l.r T4_3.l.r T5_7.r.l suffix2308 = some suffix2309 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_8.r.l.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_7.r.l.v) T1_5.r.r T2_8.r.l T3_8.l.r T4_3.l.r T5_7.r.l ([2218341589237888642] ++ tail) = some tail from by
      intro tail
      rfl) suffix2309
  | decide +kernel

theorem ok_root_8_3_7_b25_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_8.r.l.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_7.r.r.v) T1_5.r.r T2_8.r.l T3_8.l.r T4_3.l.r T5_7.r.r suffix2309 = some suffix2342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_8.r.l.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_7.r.r.v) T1_5.r.r T2_8.r.l T3_8.l.r T4_3.l.r T5_7.r.r ([0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2641178852172231770, 1640694027214910722, 5, 6721720022924422, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2342
  | decide +kernel


end MUB6Joint.Seed0Native.Slab05_08
