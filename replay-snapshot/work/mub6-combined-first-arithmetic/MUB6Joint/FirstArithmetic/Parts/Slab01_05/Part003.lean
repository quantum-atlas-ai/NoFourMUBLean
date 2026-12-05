import MUB6Joint.FirstArithmetic.Parts.Slab01_05.Part002

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab01_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_4_2_11_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_2.r.v).add T5_11.l.v) T1_1.r T2_5.r T3_4.r T4_2.r T5_11.l suffix2060 = some suffix2061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_2.r.v).add T5_11.l.v) T1_1.r T2_5.r T3_4.r T4_2.r T5_11.l ([4608836753630273750] ++ tail) = some tail from by
      intro tail
      rfl) suffix2061
  | decide +kernel

theorem ok_root_4_2_11_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_2.r.v).add T5_11.r.v) T1_1.r T2_5.r T3_4.r T4_2.r T5_11.r suffix2061 = some suffix2062 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_2.r.v).add T5_11.r.v) T1_1.r T2_5.r T3_4.r T4_2.r T5_11.r ([4303558887381787714] ++ tail) = some tail from by
      intro tail
      rfl) suffix2062
  | decide +kernel

theorem ok_root_4_2_11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_1.v).add T2_5.v).add T3_4.v).add T4_2.v).add T5_11.v) T1_1 T2_5 T3_4 T4_2 T5_11 suffix1255 = some suffix2062 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_1 T2_5 T3_4 T4_2 T5_11 suffix1256 = some suffix2062
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2052)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1596)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1302)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1301)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1301)
            · exact ok_root_4_2_11_b0
            · exact ok_root_4_2_11_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1302)
            · exact ok_root_4_2_11_b2
            · exact ok_root_4_2_11_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1582)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1576)
            · exact ok_root_4_2_11_b4
            · exact ok_root_4_2_11_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1595)
            · exact ok_root_4_2_11_b6
            · exact ok_root_4_2_11_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1654)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1652)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1651)
            · exact ok_root_4_2_11_b8
            · exact ok_root_4_2_11_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1653)
            · exact ok_root_4_2_11_b10
            · exact ok_root_4_2_11_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2024)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2006)
            · exact ok_root_4_2_11_b12
            · exact ok_root_4_2_11_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2046)
            · exact ok_root_4_2_11_b14
            · exact ok_root_4_2_11_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2055)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2053)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2053)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2053)
            · exact ok_root_4_2_11_b16
            · exact ok_root_4_2_11_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2053)
            · exact ok_root_4_2_11_b18
            · exact ok_root_4_2_11_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2054)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2054)
            · exact ok_root_4_2_11_b20
            · exact ok_root_4_2_11_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2055)
            · exact ok_root_4_2_11_b22
            · exact ok_root_4_2_11_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2058)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2057)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2056)
            · exact ok_root_4_2_11_b24
            · exact ok_root_4_2_11_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2058)
            · exact ok_root_4_2_11_b26
            · exact ok_root_4_2_11_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2060)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2059)
            · exact ok_root_4_2_11_b28
            · exact ok_root_4_2_11_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2061)
            · exact ok_root_4_2_11_b30
            · exact ok_root_4_2_11_b31

theorem ok_root_4_2 : run_root_4 T4_2 suffix935 = some suffix2062 := by
  have h12 : allH [] run_root_4_2 suffix2062 = some suffix2062 := rfl
  have h11 := prepend (f := run_root_4_2) ok_root_4_2_11 h12
  have h10 := prepend (f := run_root_4_2) ok_root_4_2_10 h11
  have h9 := prepend (f := run_root_4_2) ok_root_4_2_9 h10
  have h8 := prepend (f := run_root_4_2) ok_root_4_2_8 h9
  have h7 := prepend (f := run_root_4_2) ok_root_4_2_7 h8
  have h6 := prepend (f := run_root_4_2) ok_root_4_2_6 h7
  have h5 := prepend (f := run_root_4_2) ok_root_4_2_5 h6
  have h4 := prepend (f := run_root_4_2) ok_root_4_2_4 h5
  have h3 := prepend (f := run_root_4_2) ok_root_4_2_3 h4
  have h2 := prepend (f := run_root_4_2) ok_root_4_2_2 h3
  have h1 := prepend (f := run_root_4_2) ok_root_4_2_1 h2
  have h0 := prepend (f := run_root_4_2) ok_root_4_2_0 h1
  exact h0

theorem ok_root_4_3 : run_root_4 T4_3 suffix2062 = some suffix2065 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_3 ([0, 0, 3474447955605005302] ++ tail) = some tail from by
      intro tail
      rfl) suffix2065
  | decide +kernel

theorem ok_root_4_4 : run_root_4 T4_4 suffix2065 = some suffix2065 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2065
  | decide +kernel

theorem ok_root_4_5 : run_root_4 T4_5 suffix2065 = some suffix2065 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2065
  | decide +kernel

theorem ok_root_4_6 : run_root_4 T4_6 suffix2065 = some suffix2065 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2065
  | decide +kernel

theorem ok_root_4_7 : run_root_4 T4_7 suffix2065 = some suffix2065 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2065
  | decide +kernel

theorem ok_root_4_8 : run_root_4 T4_8 suffix2065 = some suffix2065 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2065
  | decide +kernel

theorem ok_root_4_9 : run_root_4 T4_9 suffix2065 = some suffix2065 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2065
  | decide +kernel

theorem ok_root_4_10 : run_root_4 T4_10 suffix2065 = some suffix2065 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2065
  | decide +kernel

theorem ok_root_4_11 : run_root_4 T4_11 suffix2065 = some suffix2065 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2065
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix64 = some suffix2065 := by
  have h12 : allH [] run_root_4 suffix2065 = some suffix2065 := rfl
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

theorem ok_root_5 : run_root T3_5 suffix2065 = some suffix2226 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([2868130329552492458, 0, 1399509806050713606, 1, 0, 0, 477380447899406982, 1436540583941248650, 0, 1, 2247294009255654094, 1, 3093495974174134598, 1, 3184041855868613414, 0, 3381811901629273618, 13, 3003465552901588122, 0, 0, 493534666211450974, 1141322331242070262, 2046377510805840174, 1290109020994801670, 2920515874297798662, 3325444248343937030, 0, 0, 9, 755986463782345114, 9, 9, 638629772549767958, 1152918674093561378, 1236776630775243638, 1561971492635313682, 9, 9, 2318159502064489922, 9, 9, 2706659209734493618, 0, 1947729061273166702, 2182794755981379026, 9, 9, 9, 9, 2741676232366679530, 9, 2003666831299355658, 0, 1958034817079468038, 2229278967034118630, 2200749294802485254, 2526515387942101006, 1454660423957742022, 1427638251289010254, 3048468128680820742, 1, 3192301300975108102, 1, 2794838053134893062, 3309404221258240006, 2983557799639777286, 3502446951147937862, 2345545991770464262, 3511604588733685766, 1, 3637423448325570566, 1, 0, 2580559063352563146, 2796599036894889338, 13, 17, 1905019179943093370, 17, 3539824993466270262, 17, 17, 3354835238080484538, 3701409146227618858, 2598564667022668486, 4287423227653476390, 4467197004104327214, 3890542737338975530, 3246880865670815750, 0, 2632610524401614854, 2948833019460477350, 3118620549839667206, 3191389682326201118, 1904429885349093446, 2498319649299767454, 1, 3435196034222366726, 3736659539952066566, 1, 3280416696529403910, 3718065029646172414, 9, 3942883915934687606, 9, 9, 1, 3817311870229127174, 4024257069969784838, 1, 0, 2930897785049523714, 2193248628935852942, 13, 3453508855481279382, 2895810393506930870, 3556533095779116290, 13, 2859166016776172278, 9, 4070132568913912390, 13, 13, 3444704448228155398, 3408833499561649118, 3665037301464850494, 1, 2706660017021349990, 2552152730145849350, 2859403451150467078, 3371280501058302510, 9, 0, 9, 1, 4042131920427663366, 4386123707488587782, 3645832324792369158, 4088116181609275750, 3336389633831763974, 0, 13, 0, 0, 2605517119565783958, 13, 9, 9, 3308307591715217414, 13, 2795030167350034438, 2957910587585134910, 3645682426340384774, 3637395578849125118, 9, 3453166092449398790, 13, 2398342731302561354, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2226
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix2226 = some suffix2248 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([2733584866368033890, 0, 2426749714093991090, 1767559417541275654, 1696652999770472454, 2272734522752124698, 2020453778425571818, 1543397673407515734, 2325003179989987334, 2254395116392452278, 2875812252641428986, 0, 0, 3443663008415356994, 5, 0, 5, 3970013080976364334, 0, 5, 5, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2248
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix2248 = some suffix2254 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([3335381725274679058, 1634056106311657130, 4132046167884174158, 2853314252683633482, 5, 3424435943271044994] ++ tail) = some tail from by
      intro tail
      rfl) suffix2254
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix2254 = some suffix2255 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2255
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix2255 = some suffix2255 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2255
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix2255 = some suffix2260 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([13, 13, 1381219249985465758, 3526327130270066762, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2260
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix2260 = some suffix2279 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([2452161236345301770, 3100512439738719218, 2038831996303207258, 2281911779485293670, 2021710375522672310, 1904422841610194278, 2624717016207989878, 1454659914592583438, 8054637586623550, 1544396029344124318, 477377941833592294, 0, 3057264700344985034, 2472077246861417322, 0, 3273956101055700998, 3107491347496797898, 2837645994593847770, 3661778337481464570] ++ tail) = some tail from by
      intro tail
      rfl) suffix2279
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_1.v).add T2_5.v) T1_1 T2_5 L3 L4 L5 suffix0 = some suffix2279 := by
  have h12 : allH [] run_root suffix2279 = some suffix2279 := rfl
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


end MUB6Joint.Seed0Native.Slab01_05
