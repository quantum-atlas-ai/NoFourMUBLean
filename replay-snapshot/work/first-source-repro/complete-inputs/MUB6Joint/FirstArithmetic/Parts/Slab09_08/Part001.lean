import MUB6Joint.FirstArithmetic.Parts.Slab09_08.Part000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab09_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_9_0_4_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.r T4_0.l T5_4.r suffix897 = some suffix899 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.r T4_0.l T5_4.r ([0, 3743627533993623550] ++ tail) = some tail from by
      intro tail
      rfl) suffix899
  | decide +kernel

theorem ok_root_9_0_4_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.r T4_0.r T5_4.l suffix899 = some suffix899 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.r T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix899
  | decide +kernel

theorem ok_root_9_0_4_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.r T4_0.r T5_4.r suffix899 = some suffix904 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.r T4_0.r T5_4.r ([0, 21, 3182383029446062078, 2803817615055974094, 2290847276935720022] ++ tail) = some tail from by
      intro tail
      rfl) suffix904
  | decide +kernel

theorem ok_root_9_0_4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_8.v).add T3_9.v).add T4_0.v).add T5_4.v) T1_9 T2_8 T3_9 T4_0 T5_4 suffix62 = some suffix904 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_9 T2_8 T3_9 T4_0 T5_4 suffix63 = some suffix904
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix71)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix71)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix67)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix65)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix64)
            · exact ok_root_9_0_4_b0
            · exact ok_root_9_0_4_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix66)
            · exact ok_root_9_0_4_b2
            · exact ok_root_9_0_4_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix69)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix68)
            · exact ok_root_9_0_4_b4
            · exact ok_root_9_0_4_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix70)
            · exact ok_root_9_0_4_b6
            · exact ok_root_9_0_4_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix71)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix71)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix71)
            · exact ok_root_9_0_4_b8
            · exact ok_root_9_0_4_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix71)
            · exact ok_root_9_0_4_b10
            · exact ok_root_9_0_4_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix71)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix71)
            · exact ok_root_9_0_4_b12
            · exact ok_root_9_0_4_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix71)
            · exact ok_root_9_0_4_b14
            · exact ok_root_9_0_4_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix897)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix111)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix87)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix77)
            · exact ok_root_9_0_4_b16
            · exact ok_root_9_0_4_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix101)
            · exact ok_root_9_0_4_b18
            · exact ok_root_9_0_4_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix381)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix179)
            · exact ok_root_9_0_4_b20
            · exact ok_root_9_0_4_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix502)
            · exact ok_root_9_0_4_b22
            · exact ok_root_9_0_4_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix897)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix897)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix897)
            · exact ok_root_9_0_4_b24
            · exact ok_root_9_0_4_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix897)
            · exact ok_root_9_0_4_b26
            · exact ok_root_9_0_4_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix899)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix897)
            · exact ok_root_9_0_4_b28
            · exact ok_root_9_0_4_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix899)
            · exact ok_root_9_0_4_b30
            · exact ok_root_9_0_4_b31

theorem ok_root_9_0_5 : run_root_9_0 T5_5 suffix904 = some suffix1015 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_5 ([0, 17, 4183850282842240834, 4607322672636306754, 0, 0, 17, 17, 17, 3531143161984431722, 0, 17, 2900325864332771702, 17, 17, 3111995903488460882, 17, 17, 3922642700029802786, 4517118153902664442, 17, 0, 17, 17, 17, 17, 4021721032201955954, 17, 17, 3053448013300509674, 17, 17, 4481518454562770942, 4418037342713819110, 17, 4246899935130849230, 17, 17, 17, 0, 4363994894943712262, 3670440106121721506, 2776075158908041202, 4021790505468689590, 4072049954950050626, 9, 0, 3080653771785630366, 2379591765016442082, 17, 5, 3652434349019625058, 2622935222508844986, 17, 2496658348166871114, 2207963274744426950, 1767815136875115650, 2045688209253331782, 1659561422708798810, 3503809194727032454, 2415286773992125842, 1966228219866568562, 9, 2567059678458087534, 2270951409119655522, 1839907322101495818, 1830777149468964730, 2549994797750286234, 2020288938861287562, 0, 21, 9, 9, 21, 9, 0, 4400022123540503598, 9, 3886611689411230706, 2776092054990617498, 21, 4085358835046539262, 9, 4215829968072542570, 9, 9, 9, 3413735767933094750, 2658321973188229802, 2119341218398239418, 9, 9, 9, 9, 9, 3109349601240256326, 2875048462250057158, 9, 9, 2460735919510150010, 2137496637863467730, 9, 2811753288690760010, 0, 3450564271004069886, 3207088845168472062, 0, 2542407076285025678, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1015
  | decide +kernel

theorem ok_root_9_0_6 : run_root_9_0 T5_6 suffix1015 = some suffix1016 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_6 ([3580369482942318674] ++ tail) = some tail from by
      intro tail
      rfl) suffix1016
  | decide +kernel

theorem ok_root_9_0_7 : run_root_9_0 T5_7 suffix1016 = some suffix1016 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1016
  | decide +kernel

theorem ok_root_9_0_8 : run_root_9_0 T5_8 suffix1016 = some suffix1016 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1016
  | decide +kernel

theorem ok_root_9_0_9 : run_root_9_0 T5_9 suffix1016 = some suffix1016 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1016
  | decide +kernel

theorem ok_root_9_0_10 : run_root_9_0 T5_10 suffix1016 = some suffix1016 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1016
  | decide +kernel

theorem ok_root_9_0_11 : run_root_9_0 T5_11 suffix1016 = some suffix1016 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1016
  | decide +kernel

theorem ok_root_9_0 : run_root_9 T4_0 suffix59 = some suffix1016 := by
  have h12 : allH [] run_root_9_0 suffix1016 = some suffix1016 := rfl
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

theorem ok_root_9_1 : run_root_9 T4_1 suffix1016 = some suffix1037 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([0, 0, 3380391330168436602, 3629896958470743194, 3011955518382241210, 0, 2138634619513682290, 1697184832720468754, 0, 2372016648614836634, 2111156350761744538, 2119922035415488546, 1768847388551256562, 1822675500707371346, 2020938913441643330, 2002757784301664954, 2363045419483724594, 0, 2299775843929692370, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1037
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix1037 = some suffix1038 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([2867980483998774158] ++ tail) = some tail from by
      intro tail
      rfl) suffix1038
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix1038 = some suffix1038 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1038
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix1038 = some suffix1038 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1038
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix1038 = some suffix1038 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1038
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix1038 = some suffix1038 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1038
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix1038 = some suffix1038 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1038
  | decide +kernel

theorem ok_root_9_8 : run_root_9 T4_8 suffix1038 = some suffix1038 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1038
  | decide +kernel

theorem ok_root_9_9 : run_root_9 T4_9 suffix1038 = some suffix1038 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1038
  | decide +kernel

theorem ok_root_9_10 : run_root_9 T4_10 suffix1038 = some suffix1038 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1038
  | decide +kernel

theorem ok_root_9_11 : run_root_9 T4_11 suffix1038 = some suffix1046 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_11 ([0, 0, 5, 4328406729407600274, 3770284835143162138, 3616397753926457682, 0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1046
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix59 = some suffix1046 := by
  have h12 : allH [] run_root_9 suffix1046 = some suffix1046 := rfl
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

noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_9.v).add T2_8.v).add T3_10.v).add v.v) T1_9 T2_8 T3_10 v L5

noncomputable def run_root_10_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_8.v).add T3_10.v).add T4_0.v).add v.v) T1_9 T2_8 T3_10 T4_0 v

theorem ok_root_10_0_0 : run_root_10_0 T5_0 suffix1046 = some suffix1046 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1046
  | decide +kernel

theorem ok_root_10_0_1 : run_root_10_0 T5_1 suffix1046 = some suffix1046 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1046
  | decide +kernel

theorem ok_root_10_0_2 : run_root_10_0 T5_2 suffix1046 = some suffix1046 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1046
  | decide +kernel

theorem ok_root_10_0_3 : run_root_10_0 T5_3 suffix1046 = some suffix1047 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1047
  | decide +kernel

theorem ok_root_10_0_4 : run_root_10_0 T5_4 suffix1047 = some suffix1295 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_4 ([0, 3431748846158776714, 3688980265603201418, 0, 3598556937569765834, 2972883268871723610, 2586623798946986850, 0, 9, 3643901157875681882, 3643619889057712490, 1, 1, 9, 9, 3126181243055413778, 9, 1, 1, 1, 0, 3481288150660360402, 17, 17, 3062454253258008986, 17, 0, 17, 3571360238183065682, 3395720161701996362, 1, 17, 3976683598896343770, 3751504008085055914, 17, 3197940396995921946, 3161665506941167394, 2435, 2467, 2828407097385585026, 2702165922317346818, 1, 3571369489642494290, 3724666815285820550, 2467, 17, 1, 3188553981758434098, 0, 17, 17, 17, 2467, 17, 17, 17, 2467, 2467, 2990396023054371242, 17, 1900524522732776702, 17, 1, 17, 3395894910515449854, 0, 17, 3913633366575860546, 17, 1, 17, 1, 17, 3832568556102872390, 3526324240672426914, 1, 1, 17, 1, 1, 1, 1, 1, 1, 2404927752817430294, 0, 13, 13, 0, 13, 3688681199617706834, 13, 13, 2865723134404681334, 943007150851325618, 13, 2447, 2252798178126843342, 1353674741377506918, 13, 3091166997452820278, 13, 13, 1435460813962411238, 13, 0, 3463545197788731938, 3350683498237794594, 2596122880672504538, 2505858309957876210, 13, 3652678788266548798, 2641352741900778854, 0, 3526323378227595674, 3278625965306066914, 2703496788815215410, 2478335206893811994, 3206567632760138338, 3008409815798274234, 2415257616629283762, 2271134362462321106, 3734077834736675990, 3859589311765507074, 13, 2874932640970759390, 13, 3472350086777895990, 2631650300405849326, 2435, 2459, 2447, 2459, 1954777750576741598, 1783650722395453842, 1227416257582595134, 1317321798689225218, 2479, 2467, 2447, 2459, 2640384822008614582, 2504718281105309294, 1786108265868369710, 1632836799996886454, 0, 3062453616694982274, 17, 2325257379748247482, 17, 3553345155278060090, 3305647652262754538, 2667688528841800474, 2505541895556430258, 3269618275750165170, 17, 2487447709661789042, 2459, 1937328684415317218, 2459, 1524400313870579386, 1783994538352703314, 1784179659781436962, 1380258282383341698, 2467, 2467, 2459, 1740774890069293474, 2306287819644992582, 2162393319705934274, 1623654327547591562, 1632521218911369746, 0, 1948185685705882418, 1894019864608111034, 13, 2128452738239954030, 13, 1151818771837483866, 1219148904113633738, 1219469841023130330, 1201367722101692922, 1088587967204686770, 1142446844312287818, 1615698033120926974, 1570526062477745090, 13, 1516588694943333146, 13, 1390337877874728038, 13, 1444003404094372594, 816444573533339526, 1149505469757259038, 926150071131569470, 1043015679965396038, 0, 13, 3743384100390940126, 13, 3217487714275971070, 3181203898935431166, 13, 2281803531804712894, 1, 1, 2092449814195740670, 1, 13, 1, 0, 3860002701461827022, 3832567901814488366, 2983265321956925038, 2820995461622529318, 3544724339443178902, 17, 2784957405148749350, 2658707477012413734, 1, 3824316951332523902, 13, 2992501365231107942, 3144796955363627006, 3090195318965174270, 2146502578693176806, 2047265465238740094, 2820322097836056542, 2693772964880449334, 1948194257781006062, 1866945261998177598, 1, 3082195504422637566, 2416859130614468374, 2308632380026527206, 1, 1, 1, 2200413712567172798, 1876717394860695038, 1858404740937161886, 1839394998331785190, 1694937474917769214, 1426005974950092374, 861868138436329470, 0, 1, 3406577299676806874] ++ tail) = some tail from by
      intro tail
      rfl) suffix1295
  | decide +kernel

theorem ok_root_10_0_5 : run_root_10_0 T5_5 suffix1295 = some suffix1326 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_5 ([0, 0, 17, 2882310274728586438, 17, 0, 3422741073573608838, 0, 17, 5, 17, 5, 2234671459962189754, 17, 1740643232259242138, 5, 17, 5, 1560842388694293034, 2810252189971238106, 2100025461978004838, 1858211673567214570, 1867069614118443914, 1604505473388478462, 1488837064408005974, 2180734546079210630, 3148285865212628990, 17, 3986266371586109438, 2019585311548272086, 1515049516656517118] ++ tail) = some tail from by
      intro tail
      rfl) suffix1326
  | decide +kernel

theorem ok_root_10_0_6 : run_root_10_0 T5_6 suffix1326 = some suffix1327 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_6 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1327
  | decide +kernel

theorem ok_root_10_0_7 : run_root_10_0 T5_7 suffix1327 = some suffix1327 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1327
  | decide +kernel

theorem ok_root_10_0_8 : run_root_10_0 T5_8 suffix1327 = some suffix1327 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1327
  | decide +kernel

theorem ok_root_10_0_9 : run_root_10_0 T5_9 suffix1327 = some suffix1327 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1327
  | decide +kernel

theorem ok_root_10_0_10 : run_root_10_0 T5_10 suffix1327 = some suffix1327 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1327
  | decide +kernel

theorem ok_root_10_0_11 : run_root_10_0 T5_11 suffix1327 = some suffix1327 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1327
  | decide +kernel

theorem ok_root_10_0 : run_root_10 T4_0 suffix1046 = some suffix1327 := by
  have h12 : allH [] run_root_10_0 suffix1327 = some suffix1327 := rfl
  have h11 := prepend (f := run_root_10_0) ok_root_10_0_11 h12
  have h10 := prepend (f := run_root_10_0) ok_root_10_0_10 h11
  have h9 := prepend (f := run_root_10_0) ok_root_10_0_9 h10
  have h8 := prepend (f := run_root_10_0) ok_root_10_0_8 h9
  have h7 := prepend (f := run_root_10_0) ok_root_10_0_7 h8
  have h6 := prepend (f := run_root_10_0) ok_root_10_0_6 h7
  have h5 := prepend (f := run_root_10_0) ok_root_10_0_5 h6
  have h4 := prepend (f := run_root_10_0) ok_root_10_0_4 h5
  have h3 := prepend (f := run_root_10_0) ok_root_10_0_3 h4
  have h2 := prepend (f := run_root_10_0) ok_root_10_0_2 h3
  have h1 := prepend (f := run_root_10_0) ok_root_10_0_1 h2
  have h0 := prepend (f := run_root_10_0) ok_root_10_0_0 h1
  exact h0

theorem ok_root_10_1 : run_root_10 T4_1 suffix1327 = some suffix1339 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_1 ([0, 13, 0, 1417583986464291634, 1507440964358789746, 1786602431165307770, 13, 0, 0, 1795486777175431962, 1966482808347036678, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1339
  | decide +kernel

theorem ok_root_10_2 : run_root_10 T4_2 suffix1339 = some suffix1339 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1339
  | decide +kernel

theorem ok_root_10_3 : run_root_10 T4_3 suffix1339 = some suffix1339 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1339
  | decide +kernel

theorem ok_root_10_4 : run_root_10 T4_4 suffix1339 = some suffix1339 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1339
  | decide +kernel

theorem ok_root_10_5 : run_root_10 T4_5 suffix1339 = some suffix1339 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1339
  | decide +kernel

theorem ok_root_10_6 : run_root_10 T4_6 suffix1339 = some suffix1339 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1339
  | decide +kernel

theorem ok_root_10_7 : run_root_10 T4_7 suffix1339 = some suffix1339 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1339
  | decide +kernel

theorem ok_root_10_8 : run_root_10 T4_8 suffix1339 = some suffix1339 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1339
  | decide +kernel

theorem ok_root_10_9 : run_root_10 T4_9 suffix1339 = some suffix1339 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1339
  | decide +kernel

theorem ok_root_10_10 : run_root_10 T4_10 suffix1339 = some suffix1340 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_10 ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1340
  | decide +kernel

theorem ok_root_10_11 : run_root_10 T4_11 suffix1340 = some suffix1343 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_11 ([0, 2774224356905757642, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1343
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix1046 = some suffix1343 := by
  have h12 : allH [] run_root_10 suffix1343 = some suffix1343 := rfl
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

theorem ok_root_11 : run_root T3_11 suffix1343 = some suffix1343 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1343
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_9.v).add T2_8.v) T1_9 T2_8 L3 L4 L5 suffix0 = some suffix1343 := by
  have h12 : allH [] run_root suffix1343 = some suffix1343 := rfl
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


end MUB6Joint.Seed0Native.Slab09_08
