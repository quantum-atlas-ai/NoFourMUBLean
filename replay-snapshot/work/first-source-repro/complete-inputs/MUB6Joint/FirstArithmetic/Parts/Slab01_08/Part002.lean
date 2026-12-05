import MUB6Joint.FirstArithmetic.Parts.Slab01_08.Part001

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab01_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_1_0_4_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_1.l.v).add T4_0.r.v).add T5_4.r.v) T1_1.r T2_8.l T3_1.l T4_0.r T5_4.r suffix1543 = some suffix2414 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_1.r T2_8.l T3_1.l T4_0.r T5_4.r suffix1544 = some suffix2414
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1951)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1790)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1674)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1610)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1577)
            · exact ok_root_1_0_4_b19_b0
            · exact ok_root_1_0_4_b19_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1643)
            · exact ok_root_1_0_4_b19_b2
            · exact ok_root_1_0_4_b19_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1728)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1699)
            · exact ok_root_1_0_4_b19_b4
            · exact ok_root_1_0_4_b19_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1757)
            · exact ok_root_1_0_4_b19_b6
            · exact ok_root_1_0_4_b19_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1901)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1845)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1818)
            · exact ok_root_1_0_4_b19_b8
            · exact ok_root_1_0_4_b19_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1871)
            · exact ok_root_1_0_4_b19_b10
            · exact ok_root_1_0_4_b19_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1917)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1902)
            · exact ok_root_1_0_4_b19_b12
            · exact ok_root_1_0_4_b19_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1923)
            · exact ok_root_1_0_4_b19_b14
            · exact ok_root_1_0_4_b19_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2198)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2083)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2017)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1984)
            · exact ok_root_1_0_4_b19_b16
            · exact ok_root_1_0_4_b19_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2050)
            · exact ok_root_1_0_4_b19_b18
            · exact ok_root_1_0_4_b19_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2132)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2104)
            · exact ok_root_1_0_4_b19_b20
            · exact ok_root_1_0_4_b19_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2165)
            · exact ok_root_1_0_4_b19_b22
            · exact ok_root_1_0_4_b19_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2328)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2262)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2229)
            · exact ok_root_1_0_4_b19_b24
            · exact ok_root_1_0_4_b19_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2295)
            · exact ok_root_1_0_4_b19_b26
            · exact ok_root_1_0_4_b19_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2364)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2339)
            · exact ok_root_1_0_4_b19_b28
            · exact ok_root_1_0_4_b19_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2381)
            · exact ok_root_1_0_4_b19_b30
            · exact ok_root_1_0_4_b19_b31

theorem ok_root_1_0_4_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_1.r.v).add T4_0.l.v).add T5_4.l.v) T1_1.r T2_8.l T3_1.r T4_0.l T5_4.l suffix2414 = some suffix2414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_1.r.v).add T4_0.l.v).add T5_4.l.v) T1_1.r T2_8.l T3_1.r T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2414
  | decide +kernel

theorem ok_root_1_0_4_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_1.r.v).add T4_0.l.v).add T5_4.r.v) T1_1.r T2_8.l T3_1.r T4_0.l T5_4.r suffix2414 = some suffix2415 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_1.r.v).add T4_0.l.v).add T5_4.r.v) T1_1.r T2_8.l T3_1.r T4_0.l T5_4.r ([3306350220189963818] ++ tail) = some tail from by
      intro tail
      rfl) suffix2415
  | decide +kernel

theorem ok_root_1_0_4_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_1.r.v).add T4_0.r.v).add T5_4.l.v) T1_1.r T2_8.l T3_1.r T4_0.r T5_4.l suffix2415 = some suffix2416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_1.r.v).add T4_0.r.v).add T5_4.l.v) T1_1.r T2_8.l T3_1.r T4_0.r T5_4.l ([3010629969256581426] ++ tail) = some tail from by
      intro tail
      rfl) suffix2416
  | decide +kernel

theorem ok_root_1_0_4_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_1.r.v).add T4_0.r.v).add T5_4.r.v) T1_1.r T2_8.l T3_1.r T4_0.r T5_4.r suffix2416 = some suffix2433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_1.r.v).add T4_0.r.v).add T5_4.r.v) T1_1.r T2_8.l T3_1.r T4_0.r T5_4.r ([0, 3463941021974542706, 3499301325215004154, 13, 3018608111964386978, 13, 3063578052717922098, 13, 3734456066511288242, 3725062097403376502, 3370486930620340226, 3217188965371081938, 3414872016556119658, 3370152680657900818, 13, 3028547611213067746, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2433
  | decide +kernel

theorem ok_root_1_0_4_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_1.l.v).add T4_0.l.v).add T5_4.l.v) T1_1.r T2_8.r T3_1.l T4_0.l T5_4.l suffix2433 = some suffix2433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_1.l.v).add T4_0.l.v).add T5_4.l.v) T1_1.r T2_8.r T3_1.l T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2433
  | decide +kernel

theorem ok_root_1_0_4_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_1.l.v).add T4_0.l.v).add T5_4.r.v) T1_1.r T2_8.r T3_1.l T4_0.l T5_4.r suffix2433 = some suffix2434 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_1.l.v).add T4_0.l.v).add T5_4.r.v) T1_1.r T2_8.r T3_1.l T4_0.l T5_4.r ([2678349482752292202] ++ tail) = some tail from by
      intro tail
      rfl) suffix2434
  | decide +kernel

theorem ok_root_1_0_4_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_1.l.v).add T4_0.r.v).add T5_4.l.v) T1_1.r T2_8.r T3_1.l T4_0.r T5_4.l suffix2434 = some suffix2435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_1.l.v).add T4_0.r.v).add T5_4.l.v) T1_1.r T2_8.r T3_1.l T4_0.r T5_4.l ([2903902574880761930] ++ tail) = some tail from by
      intro tail
      rfl) suffix2435
  | decide +kernel

theorem ok_root_1_0_4_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_1.l.v).add T4_0.r.v).add T5_4.r.v) T1_1.r T2_8.r T3_1.l T4_0.r T5_4.r suffix2435 = some suffix2450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_1.l.v).add T4_0.r.v).add T5_4.r.v) T1_1.r T2_8.r T3_1.l T4_0.r T5_4.r ([0, 2101888704636263162, 1543161696247027706, 1562190526630681606, 566825422668605642, 9, 1885433751234898018, 2768935822982912242, 2075118444105807162, 2328127918016940482, 1364586855518299522, 13, 2758982726321816954, 13, 2381146369200350810] ++ tail) = some tail from by
      intro tail
      rfl) suffix2450
  | decide +kernel

theorem ok_root_1_0_4_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_1.r.v).add T4_0.l.v).add T5_4.l.v) T1_1.r T2_8.r T3_1.r T4_0.l T5_4.l suffix2450 = some suffix2450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_1.r.v).add T4_0.l.v).add T5_4.l.v) T1_1.r T2_8.r T3_1.r T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2450
  | decide +kernel

theorem ok_root_1_0_4_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_1.r.v).add T4_0.l.v).add T5_4.r.v) T1_1.r T2_8.r T3_1.r T4_0.l T5_4.r suffix2450 = some suffix2450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_1.r.v).add T4_0.l.v).add T5_4.r.v) T1_1.r T2_8.r T3_1.r T4_0.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2450
  | decide +kernel

theorem ok_root_1_0_4_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_1.r.v).add T4_0.r.v).add T5_4.l.v) T1_1.r T2_8.r T3_1.r T4_0.r T5_4.l suffix2450 = some suffix2450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_1.r.v).add T4_0.r.v).add T5_4.l.v) T1_1.r T2_8.r T3_1.r T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2450
  | decide +kernel

theorem ok_root_1_0_4_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_1.r.v).add T4_0.r.v).add T5_4.r.v) T1_1.r T2_8.r T3_1.r T4_0.r T5_4.r suffix2450 = some suffix2451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_1.r.v).add T4_0.r.v).add T5_4.r.v) T1_1.r T2_8.r T3_1.r T4_0.r T5_4.r ([2668945736446248610] ++ tail) = some tail from by
      intro tail
      rfl) suffix2451
  | decide +kernel

theorem ok_root_1_0_4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_1.v).add T2_8.v).add T3_1.v).add T4_0.v).add T5_4.v) T1_1 T2_8 T3_1 T4_0 T5_4 suffix1224 = some suffix2451 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_1 T2_8 T3_1 T4_0 T5_4 suffix1225 = some suffix2451
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1400)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1397)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1394)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1235)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1226)
            · exact ok_root_1_0_4_b0
            · exact ok_root_1_0_4_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1279)
            · exact ok_root_1_0_4_b2
            · exact ok_root_1_0_4_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1395)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1394)
            · exact ok_root_1_0_4_b4
            · exact ok_root_1_0_4_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1396)
            · exact ok_root_1_0_4_b6
            · exact ok_root_1_0_4_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1399)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1398)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1397)
            · exact ok_root_1_0_4_b8
            · exact ok_root_1_0_4_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1398)
            · exact ok_root_1_0_4_b10
            · exact ok_root_1_0_4_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1399)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1399)
            · exact ok_root_1_0_4_b12
            · exact ok_root_1_0_4_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1399)
            · exact ok_root_1_0_4_b14
            · exact ok_root_1_0_4_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2433)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2414)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1419)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1403)
            · exact ok_root_1_0_4_b16
            · exact ok_root_1_0_4_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1543)
            · exact ok_root_1_0_4_b18
            · exact ok_root_1_0_4_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2415)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2414)
            · exact ok_root_1_0_4_b20
            · exact ok_root_1_0_4_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2416)
            · exact ok_root_1_0_4_b22
            · exact ok_root_1_0_4_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2450)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2434)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2433)
            · exact ok_root_1_0_4_b24
            · exact ok_root_1_0_4_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2435)
            · exact ok_root_1_0_4_b26
            · exact ok_root_1_0_4_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2450)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2450)
            · exact ok_root_1_0_4_b28
            · exact ok_root_1_0_4_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2450)
            · exact ok_root_1_0_4_b30
            · exact ok_root_1_0_4_b31

theorem ok_root_1_0_5 : run_root_1_0 T5_5 suffix2451 = some suffix2524 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_5 ([0, 1532686107804886322, 5833961443202654, 2072671906183386434, 9, 665082471832126930, 1884985150852220354, 2410695062261129834, 0, 1362042461335969798, 529650293705347078, 2270770301912158214, 1857366882386964982, 1182425924178420510, 7812936276599406, 9, 1209410701189935574, 970720981611524102, 2164026087081639942, 1777208867839029254, 2676802541910913030, 2407131586395893822, 1, 1822253713073561606, 1, 1237405567693029382, 1, 2461086727891968006, 9, 2074418805957349382, 1804045344639913990, 1723226936424132614, 2982382022841626742, 0, 3008717748302770830, 2631404913388680158, 9, 2415539093405397974, 3216446482550878374, 2865952888134300246, 5, 3153716659122861098, 3144788394299273318, 2785239131783950790, 2352964876965326854, 3126993484720813106, 2281233030233739270, 1975621472246088222, 0, 9, 224130596301694378, 9, 1173812886958007618, 1579463670366544534, 9, 666142894962188702, 503530184602173446, 9, 9, 1669740674589507966, 1318139992839495686, 9, 801145158867518794, 1570811024957695234, 9, 1151828001335066630, 9, 0, 9, 9, 2515506690467779550, 9, 1840513023462330374] ++ tail) = some tail from by
      intro tail
      rfl) suffix2524
  | decide +kernel

theorem ok_root_1_0_6 : run_root_1_0 T5_6 suffix2524 = some suffix2525 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_6 ([726019725526352546] ++ tail) = some tail from by
      intro tail
      rfl) suffix2525
  | decide +kernel

theorem ok_root_1_0_7 : run_root_1_0 T5_7 suffix2525 = some suffix2525 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2525
  | decide +kernel

theorem ok_root_1_0_8 : run_root_1_0 T5_8 suffix2525 = some suffix2525 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2525
  | decide +kernel

theorem ok_root_1_0_9 : run_root_1_0 T5_9 suffix2525 = some suffix2525 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2525
  | decide +kernel

theorem ok_root_1_0_10 : run_root_1_0 T5_10 suffix2525 = some suffix2525 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2525
  | decide +kernel

theorem ok_root_1_0_11 : run_root_1_0 T5_11 suffix2525 = some suffix2525 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2525
  | decide +kernel

theorem ok_root_1_0 : run_root_1 T4_0 suffix1223 = some suffix2525 := by
  have h12 : allH [] run_root_1_0 suffix2525 = some suffix2525 := rfl
  have h11 := prepend (f := run_root_1_0) ok_root_1_0_11 h12
  have h10 := prepend (f := run_root_1_0) ok_root_1_0_10 h11
  have h9 := prepend (f := run_root_1_0) ok_root_1_0_9 h10
  have h8 := prepend (f := run_root_1_0) ok_root_1_0_8 h9
  have h7 := prepend (f := run_root_1_0) ok_root_1_0_7 h8
  have h6 := prepend (f := run_root_1_0) ok_root_1_0_6 h7
  have h5 := prepend (f := run_root_1_0) ok_root_1_0_5 h6
  have h4 := prepend (f := run_root_1_0) ok_root_1_0_4 h5
  have h3 := prepend (f := run_root_1_0) ok_root_1_0_3 h4
  have h2 := prepend (f := run_root_1_0) ok_root_1_0_2 h3
  have h1 := prepend (f := run_root_1_0) ok_root_1_0_1 h2
  have h0 := prepend (f := run_root_1_0) ok_root_1_0_0 h1
  exact h0

theorem ok_root_1_1 : run_root_1 T4_1 suffix2525 = some suffix2692 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_1 ([0, 0, 1376821973843390462, 0, 8061977066274518, 21, 1911962765832543218, 1245324992338458914, 989094279285996066, 2334993268438464890, 989749588814965066, 0, 2156481024672030286, 13, 2129503339780861318, 2723750443882805978, 3101519996689742514, 2697176794522086378, 13, 0, 1183888515507682138, 692495866627356274, 2434670593140660738, 0, 5, 5, 5, 1588232001918335282, 21, 13, 5, 5, 5, 5, 5, 5, 5, 1903536958345312234, 5, 1669666724380670018, 2650438987012896962, 5, 5, 5, 2137873096588130898, 1750361889109440434, 1125614039669189678, 8678168532867122, 13, 1651413695067715538, 2273689625627195306, 22515791375078638, 2030240575654779050, 1615777881470793226, 2894301766348699626, 0, 5, 5, 5, 5, 5, 5, 5, 2191793928766748346, 1858378688911897682, 1921859636168750930, 5, 2821672753046747050, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2434979688536339882, 2119596357747471254, 2156011752611903090, 5, 2956851333811926690, 5, 5, 5, 2552283633117296778, 2236812315825534498, 2058140636719290706, 1143910643376272514, 2696380749106583762, 2273196316173432154, 13, 2021127012738922186, 1642921726838831346, 13, 0, 13, 2677099971446044474, 5, 13, 13, 3127846703990585426, 2902544032913683898, 13, 5, 13, 13, 2776794632195561090, 13, 2705229618653968186, 2795745814451202242, 0, 8853790570760658, 13, 17, 1062845653428160290, 13, 2093184273060128570, 13, 0, 7258472281270202, 1443210208728839762, 1525084208411719298, 0, 21, 1605763402364351478, 926282100678587418, 1426341297781731678, 2146353747150762622, 5, 423045313335390246, 1759588940500693526, 1408141761460490246, 1597591432044999746, 0, 5, 5, 2091948611372840226, 13, 5, 5, 5, 5, 2470488688979604358, 5, 5, 2911322096543986898, 5, 5, 2128418325506330630, 2290819838374835210, 0, 323401562329601458, 99076094189978414, 1201893760183186110, 719684274558234630, 1152371756819383730, 0, 13, 2263674546566976722, 1714314901071065310, 13, 2461269980600013542, 1552590252793155590, 2029953558655710482, 881414678225330182] ++ tail) = some tail from by
      intro tail
      rfl) suffix2692
  | decide +kernel

theorem ok_root_1_2 : run_root_1 T4_2 suffix2692 = some suffix2693 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_2 ([1372218506068827526] ++ tail) = some tail from by
      intro tail
      rfl) suffix2693
  | decide +kernel

theorem ok_root_1_3 : run_root_1 T4_3 suffix2693 = some suffix2693 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2693
  | decide +kernel

theorem ok_root_1_4 : run_root_1 T4_4 suffix2693 = some suffix2693 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2693
  | decide +kernel

theorem ok_root_1_5 : run_root_1 T4_5 suffix2693 = some suffix2693 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2693
  | decide +kernel

theorem ok_root_1_6 : run_root_1 T4_6 suffix2693 = some suffix2693 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2693
  | decide +kernel

theorem ok_root_1_7 : run_root_1 T4_7 suffix2693 = some suffix2693 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2693
  | decide +kernel

theorem ok_root_1_8 : run_root_1 T4_8 suffix2693 = some suffix2694 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_8 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2694
  | decide +kernel

theorem ok_root_1_9 : run_root_1 T4_9 suffix2694 = some suffix2697 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_9 ([0, 3734804823595112002, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2697
  | decide +kernel

theorem ok_root_1_10 : run_root_1 T4_10 suffix2697 = some suffix2698 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_10 ([3571642829950196114] ++ tail) = some tail from by
      intro tail
      rfl) suffix2698
  | decide +kernel

theorem ok_root_1_11 : run_root_1 T4_11 suffix2698 = some suffix2700 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_11 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2700
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix1223 = some suffix2700 := by
  have h12 : allH [] run_root_1 suffix2700 = some suffix2700 := rfl
  have h11 := prepend (f := run_root_1) ok_root_1_11 h12
  have h10 := prepend (f := run_root_1) ok_root_1_10 h11
  have h9 := prepend (f := run_root_1) ok_root_1_9 h10
  have h8 := prepend (f := run_root_1) ok_root_1_8 h9
  have h7 := prepend (f := run_root_1) ok_root_1_7 h8
  have h6 := prepend (f := run_root_1) ok_root_1_6 h7
  have h5 := prepend (f := run_root_1) ok_root_1_5 h6
  have h4 := prepend (f := run_root_1) ok_root_1_4 h5
  have h3 := prepend (f := run_root_1) ok_root_1_3 h4
  have h2 := prepend (f := run_root_1) ok_root_1_2 h3
  have h1 := prepend (f := run_root_1) ok_root_1_1 h2
  have h0 := prepend (f := run_root_1) ok_root_1_0 h1
  exact h0

theorem ok_root_2 : run_root T3_2 suffix2700 = some suffix2716 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 3018792744059959298, 0, 3117704853363619082, 2776398809024198050, 0, 13, 0, 3073328520680649930, 5, 3261578105595779122, 13, 2515717796541469094, 0, 3359691954994522778, 3386713570164648794] ++ tail) = some tail from by
      intro tail
      rfl) suffix2716
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix2716 = some suffix2728 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([3482236894782117802, 3832568057171908706, 3481288981800818778, 0, 3950075839588071746, 3451129511791663298, 3950127471004236066, 4039734837722101858, 4228885686544701610, 4580165568722975490, 0, 4141210749797675014] ++ tail) = some tail from by
      intro tail
      rfl) suffix2728
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix2728 = some suffix2745 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 3915713997529141254, 3861160551396667870, 0, 3996408611508057370, 3987937922555835086, 4609012870825365830, 4608731950116958630, 4608828136412901734, 4608686960427389678, 4203635269639952002, 4609039267609834478, 0, 3545926521216562166, 4609154659594981598, 4375988693134843910, 3817287073181573126] ++ tail) = some tail from by
      intro tail
      rfl) suffix2745
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix2745 = some suffix2764 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3281050236565778438, 0, 3664039853558607878, 1, 3916390939974619142, 4348218474636283910, 4104980449874604038, 3362493133428097030, 3682177882634063878, 4465935699185807366, 0, 0, 3799420972485574662, 2974208390847289346, 3564461185081333162, 3997325667257279430, 3879308564488794902, 4321488169304559798, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2764
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix2764 = some suffix2778 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 0, 3046819452457840902, 1, 2893662266740175454, 3118912633948860822, 3299548754280493062, 0, 2777026790179489458, 9, 3055924172332877234, 3492957908112311378, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2778
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix2778 = some suffix2784 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 0, 0, 2651322211345990930, 2642420367639413750, 2677797613825357202] ++ tail) = some tail from by
      intro tail
      rfl) suffix2784
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix2784 = some suffix2789 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([4311872231929017510, 4610354244676977078, 4424159804896835406, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2789
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix2789 = some suffix2828 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([3862832907738161158, 4519549400748544558, 4609990125507678398, 0, 3951787950084015770, 0, 4608493763746404066, 0, 21, 21, 21, 21, 0, 21, 21, 4610573414516089422, 4607346315921226426, 0, 21, 21, 0, 21, 21, 21, 21, 21, 21, 21, 21, 4322021884558789634, 4070475614649338674, 21, 4457244222517685294, 13, 4575494662151740550, 0, 3836711522780846834, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2828
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix2828 = some suffix2851 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([3426841550924473062, 4133712199878057990, 3538832815823994886, 4439238843907624966, 3978739144745308958, 4060462443778502662, 3978683986531104058, 0, 9, 3582000285330175906, 4338392495718134978, 0, 0, 0, 0, 3424383034335234586, 4382061072937384202, 0, 0, 0, 3971266194874309330, 3462029962297481546, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2851
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix2851 = some suffix3024 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([0, 0, 0, 3291179279393572666, 4215365759560147518, 3476432996560605190, 3502595829460332550, 3327008607257038854, 0, 2605837897797210398, 2903110074424500230, 2416958610646828394, 3174086273198424566, 0, 9, 2937880311917255114, 4357180391211931690, 0, 0, 2669002710508102730, 2398706848793485318, 3281421771758190598, 3335129785088087994, 818819500444090998, 0, 2318412200946975946, 9, 2084234237598816482, 9, 9, 9, 2291191742721957390, 0, 2299961754544193542, 1481278397569327110, 0, 2895110396625207302, 9, 2714799758744515610, 3281394600863091122, 3047646912957431814, 3808552732087247898, 3200857978837237766, 4132627775713756714, 2103179677368976410, 9, 1697856256884734114, 2777395483056163754, 2805687713467621382, 3345055031327459090, 0, 2625597063401693446, 1062646660238405638, 2363835295704552658, 2787048716021137414, 1733022399866355718, 2733094577141313542, 1301538558880683962, 2350876726488429890, 2958169288651526150, 0, 9, 9, 3465998166465084122, 9, 3925935923453822138, 9, 4260403620082156422, 3798692071290456794, 9, 9, 2687556277736156246, 9, 3192529919329441434, 9, 231, 3389294972592221106, 9, 9, 4286110991836321178, 9, 9, 9, 3390663246092789722, 9, 3538930507902478402, 1242575427696858166, 0, 5, 3245146185496796342, 2930079000338371866, 3798860216028633506, 1822826410406845290, 2705311904682745670, 0, 5, 5, 5, 5, 2796395810231686226, 5, 5, 17, 1417586024569117274, 5, 585132424414049046, 2062154435932459654, 5, 5, 5, 5, 5, 0, 3163756065871371438, 3591201703003438678, 5, 5, 3714518804949112390, 3960417647481191710, 5, 5, 2524965721369222974, 3154783066670509830, 5, 5, 231, 3452029249191570966, 5, 3370560445898498046, 5, 9, 5, 4023696968315984918, 5, 5, 5, 9, 5, 5, 3083728807853562554, 3546781038104468750, 5, 5, 5, 5, 5, 3317933275728583410, 5, 5, 0, 3253801029420320818, 9, 2921281946943004278, 0, 9, 9, 9, 9, 9, 9, 0, 3951612655286762686, 9, 3519803102977818118, 9, 3415939120759840638, 9, 3036976898336963090, 0, 5, 0, 5, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3024
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_1.v).add T2_8.v) T1_1 T2_8 L3 L4 L5 suffix0 = some suffix3024 := by
  have h12 : allH [] run_root suffix3024 = some suffix3024 := rfl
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


end MUB6Joint.Seed0Native.Slab01_08
