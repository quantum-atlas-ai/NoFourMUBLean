import MUB6Joint.FirstArithmetic.Parts.Slab03_10.Part000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab03_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_6_10 : run_root_6 T4_10 suffix1440 = some suffix1445 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_10 ([0, 0, 4607576759864886078, 3350684671529789498, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1445
  | decide +kernel

theorem ok_root_6_11 : run_root_6 T4_11 suffix1445 = some suffix1445 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1445
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix593 = some suffix1445 := by
  have h12 : allH [] run_root_6 suffix1445 = some suffix1445 := rfl
  have h11 := prepend (f := run_root_6) ok_root_6_11 h12
  have h10 := prepend (f := run_root_6) ok_root_6_10 h11
  have h9 := prepend (f := run_root_6) ok_root_6_9 h10
  have h8 := prepend (f := run_root_6) ok_root_6_8 h9
  have h7 := prepend (f := run_root_6) ok_root_6_7 h8
  have h6 := prepend (f := run_root_6) ok_root_6_6 h7
  have h5 := prepend (f := run_root_6) ok_root_6_5 h6
  have h4 := prepend (f := run_root_6) ok_root_6_4 h5
  have h3 := prepend (f := run_root_6) ok_root_6_3 h4
  have h2 := prepend (f := run_root_6) ok_root_6_2 h3
  have h1 := prepend (f := run_root_6) ok_root_6_1 h2
  have h0 := prepend (f := run_root_6) ok_root_6_0 h1
  exact h0

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_3.v).add T2_10.v).add T3_7.v).add v.v) T1_3 T2_10 T3_7 v L5

theorem ok_root_7_0 : run_root_7 T4_0 suffix1445 = some suffix1450 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_0 ([0, 0, 0, 3350685564274460834, 3082065717630081218] ++ tail) = some tail from by
      intro tail
      rfl) suffix1450
  | decide +kernel

theorem ok_root_7_1 : run_root_7 T4_1 suffix1450 = some suffix1454 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([0, 2534059501296818642, 0, 2407844826608310298] ++ tail) = some tail from by
      intro tail
      rfl) suffix1454
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix1454 = some suffix1454 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1454
  | decide +kernel

theorem ok_root_7_3 : run_root_7 T4_3 suffix1454 = some suffix1454 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1454
  | decide +kernel

theorem ok_root_7_4 : run_root_7 T4_4 suffix1454 = some suffix1454 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1454
  | decide +kernel

theorem ok_root_7_5 : run_root_7 T4_5 suffix1454 = some suffix1454 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1454
  | decide +kernel

theorem ok_root_7_6 : run_root_7 T4_6 suffix1454 = some suffix1454 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1454
  | decide +kernel

theorem ok_root_7_7 : run_root_7 T4_7 suffix1454 = some suffix1454 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1454
  | decide +kernel

theorem ok_root_7_8 : run_root_7 T4_8 suffix1454 = some suffix1461 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_8 ([0, 0, 9, 9, 3466713080953845234, 2967049964560881818, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1461
  | decide +kernel

noncomputable def run_root_7_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_3.v).add T2_10.v).add T3_7.v).add T4_9.v).add v.v) T1_3 T2_10 T3_7 T4_9 v

theorem ok_root_7_9_0 : run_root_7_9 T5_0 suffix1461 = some suffix1461 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1461
  | decide +kernel

theorem ok_root_7_9_1 : run_root_7_9 T5_1 suffix1461 = some suffix1461 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1461
  | decide +kernel

theorem ok_root_7_9_2 : run_root_7_9 T5_2 suffix1461 = some suffix1461 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1461
  | decide +kernel

theorem ok_root_7_9_3 : run_root_7_9 T5_3 suffix1461 = some suffix1461 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1461
  | decide +kernel

theorem ok_root_7_9_4 : run_root_7_9 T5_4 suffix1461 = some suffix1461 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1461
  | decide +kernel

theorem ok_root_7_9_5 : run_root_7_9 T5_5 suffix1461 = some suffix1461 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1461
  | decide +kernel

theorem ok_root_7_9_6 : run_root_7_9 T5_6 suffix1461 = some suffix1462 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_6 ([2984457183892756194] ++ tail) = some tail from by
      intro tail
      rfl) suffix1462
  | decide +kernel

theorem ok_root_7_9_7 : run_root_7_9 T5_7 suffix1462 = some suffix1532 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_7 ([0, 3501789228456338578, 0, 9, 3709043012764152110, 9, 9, 9, 3790195380439814822, 0, 13, 13, 13, 4077951136935330486, 4150140839872430318, 13, 13, 13, 3145882412670870994, 3682408322833514894, 0, 3502035777044639750, 9, 3808561777289056406, 3772462542806577334, 9, 3344822854514536454, 0, 13, 3826277482733780998, 3817076752269631494, 13, 13, 13, 3299364972729737222, 1, 13, 13, 2443594220168791418, 0, 3907420482649842714, 0, 4384485873428284150, 3610034215474906442, 0, 9, 3907834045050716766, 3925786673340711582, 9, 17, 3827292481870991366, 17, 4223388504923112634, 4197228743886373550, 0, 4529014623905087598, 4609244704185712814, 3443797175570539538, 3272054242018129146, 3772717699019710470, 3817086039199424518, 2985270779196367214, 2587867739121636466, 4610447848559453362, 3836212244162377610, 4611446256908198422, 5, 3111986234986133234, 5, 2092876399802063186] ++ tail) = some tail from by
      intro tail
      rfl) suffix1532
  | decide +kernel

theorem ok_root_7_9_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_7.l.v).add T4_9.l.v).add T5_8.l.v) T1_3.l T2_10.l T3_7.l T4_9.l T5_8.l suffix1533 = some suffix1545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_7.l.v).add T4_9.l.v).add T5_8.l.v) T1_3.l T2_10.l T3_7.l T4_9.l T5_8.l ([0, 9, 3654867901610291534, 3573565652460917126, 9, 9, 9, 9, 3772057776498594542, 3735808999844836198, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1545
  | decide +kernel

theorem ok_root_7_9_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_7.l.v).add T4_9.l.v).add T5_8.r.v) T1_3.l T2_10.l T3_7.l T4_9.l T5_8.r suffix1545 = some suffix1548 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_7.l.v).add T4_9.l.v).add T5_8.r.v) T1_3.l T2_10.l T3_7.l T4_9.l T5_8.r ([0, 3726414660828263458, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1548
  | decide +kernel

theorem ok_root_7_9_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_7.l.v).add T4_9.r.v).add T5_8.l.v) T1_3.l T2_10.l T3_7.l T4_9.r T5_8.l suffix1548 = some suffix1570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_7.l.v).add T4_9.r.v).add T5_8.l.v) T1_3.l T2_10.l T3_7.l T4_9.r T5_8.l ([0, 13, 4050094455795388838, 3825494991048069126, 3806961829225762822, 13, 13, 13, 2965132107043893878, 13, 4158725650568446734, 4257294711925158830, 9, 9, 4212848204207804710, 4293297348298649998, 4608044414960164870, 4282931875274433102, 3334919213451863022, 3127331538387059922, 13, 2901153785607169506] ++ tail) = some tail from by
      intro tail
      rfl) suffix1570
  | decide +kernel

theorem ok_root_7_9_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_7.l.v).add T4_9.r.v).add T5_8.r.v) T1_3.l T2_10.l T3_7.l T4_9.r T5_8.r suffix1570 = some suffix1577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_7.l.v).add T4_9.r.v).add T5_8.r.v) T1_3.l T2_10.l T3_7.l T4_9.r T5_8.r ([0, 17, 4409207958689280670, 17, 2892339695641286234, 2675146369579792562, 2504010031560099890] ++ tail) = some tail from by
      intro tail
      rfl) suffix1577
  | decide +kernel

theorem ok_root_7_9_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_7.r.v).add T4_9.l.v).add T5_8.l.v) T1_3.l T2_10.l T3_7.r T4_9.l T5_8.l suffix1577 = some suffix1578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_7.r.v).add T4_9.l.v).add T5_8.l.v) T1_3.l T2_10.l T3_7.r T4_9.l T5_8.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1578
  | decide +kernel

theorem ok_root_7_9_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_7.r.v).add T4_9.l.v).add T5_8.r.v) T1_3.l T2_10.l T3_7.r T4_9.l T5_8.r suffix1578 = some suffix1579 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_7.r.v).add T4_9.l.v).add T5_8.r.v) T1_3.l T2_10.l T3_7.r T4_9.l T5_8.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1579
  | decide +kernel

theorem ok_root_7_9_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_7.r.v).add T4_9.r.v).add T5_8.l.v) T1_3.l T2_10.l T3_7.r T4_9.r T5_8.l suffix1579 = some suffix1584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_7.r.v).add T4_9.r.v).add T5_8.l.v) T1_3.l T2_10.l T3_7.r T4_9.r T5_8.l ([0, 13, 9, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1584
  | decide +kernel

theorem ok_root_7_9_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_7.r.v).add T4_9.r.v).add T5_8.r.v) T1_3.l T2_10.l T3_7.r T4_9.r T5_8.r suffix1584 = some suffix1585 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_7.r.v).add T4_9.r.v).add T5_8.r.v) T1_3.l T2_10.l T3_7.r T4_9.r T5_8.r ([1243450890097904942] ++ tail) = some tail from by
      intro tail
      rfl) suffix1585
  | decide +kernel

theorem ok_root_7_9_8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_7.l.v).add T4_9.l.v).add T5_8.l.v) T1_3.l T2_10.r T3_7.l T4_9.l T5_8.l suffix1585 = some suffix1599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_7.l.v).add T4_9.l.v).add T5_8.l.v) T1_3.l T2_10.r T3_7.l T4_9.l T5_8.l ([0, 3371317094493122566, 3181946085144465414, 3398821605193142990, 3245663870281896766, 3673268941665792230, 3537949760713126190, 2858188112862958542, 2497776980191401098, 3084075466755887230, 3110591667698528262, 2750180483588173830, 2174182320065810870, 1228444110763709014] ++ tail) = some tail from by
      intro tail
      rfl) suffix1599
  | decide +kernel

theorem ok_root_7_9_8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_7.l.v).add T4_9.l.v).add T5_8.r.v) T1_3.l T2_10.r T3_7.l T4_9.l T5_8.r suffix1599 = some suffix1604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_7.l.v).add T4_9.l.v).add T5_8.r.v) T1_3.l T2_10.r T3_7.l T4_9.l T5_8.r ([0, 3271797337814463102, 2101169856014153122, 5, 619951926846420186] ++ tail) = some tail from by
      intro tail
      rfl) suffix1604
  | decide +kernel

theorem ok_root_7_9_8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_7.l.v).add T4_9.r.v).add T5_8.l.v) T1_3.l T2_10.r T3_7.l T4_9.r T5_8.l suffix1604 = some suffix1744 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_7.l.v).add T4_9.r.v).add T5_8.l.v) T1_3.l T2_10.r T3_7.l T4_9.r T5_8.l ([0, 3316781584596750342, 3163254740305195014, 13, 13, 13, 2253756940699333094, 13, 1, 2578094489368514566, 0, 13, 3010615931831717894, 13, 13, 13, 13, 13, 13, 1, 2731489512188612614, 1, 1, 13, 13, 13, 13, 3443189953657622534, 3425008420841246726, 3582212462103977990, 3590947008362393606, 3074185501481529350, 2974965615157637126, 13, 3118333488201347078, 3101013156457336838, 3046838011002466310, 3235584816022732806, 3190328951900753926, 2695971085466554374, 2551741591173181446, 13, 2686172599292088326, 0, 3001441598286835718, 3037268059463708678, 3117928516360056838, 17, 2560335554520141830, 2551134832679448582, 13, 2649466700771569670, 2695319977740120070, 2704151229440217094, 2811868442673721350, 2820620555339984902, 2227192310502305798, 2181997984621441030, 13, 2271384191708303366, 3442802887036055558, 3510075337842872326, 3626623978974695430, 3743273349568393222, 2920720118121746438, 2920447413518807046, 3072936946720624646, 3099496809873551366, 3019631669598998534, 3046424513206693894, 3181031490300563462, 3225711236384862214, 2443505683773673478, 2389242560225570822, 2577804819283816454, 2523383443462991878, 3797901974656614406, 3706752761739501694, 2929850866262213134, 0, 13, 1938997547582156958, 13, 13, 13, 13, 1533814318942654598, 13, 13, 13, 13, 2200496227478950374, 2110248338841104894, 2271806523698131478, 2163412269536580230, 9, 9, 13, 13, 1669326927522697358, 1489015816727777462, 1839645677734392286, 1686259407768433214, 1088608866221339374, 863332127888446278, 13, 1078730854771917882, 13, 2135862906982696322, 3091988331013029894, 0, 1, 5, 1, 1903047503984947206, 1821841973271154694, 13, 1920305722549399558, 2614457297102336006, 2605265328455323654, 2766929057562054662, 2757631578807169030, 2002293692483293190, 1894031362478551046, 2127673546660556806, 2019288140148461574, 1, 2191092595717246982, 1, 1, 1597084144246419462, 1443829807031382022, 1731541523410038790, 1569183290113658886, 3118324383905964038, 2802267877169430534, 2047523743783993606, 1132862011352322782, 13, 1334626794202031354] ++ tail) = some tail from by
      intro tail
      rfl) suffix1744
  | decide +kernel

theorem ok_root_7_9_8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_7.l.v).add T4_9.r.v).add T5_8.r.v) T1_3.l T2_10.r T3_7.l T4_9.r T5_8.r suffix1744 = some suffix1776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_7.l.v).add T4_9.r.v).add T5_8.r.v) T1_3.l T2_10.r T3_7.l T4_9.r T5_8.r ([0, 0, 5, 17, 2298097934932660230, 3662836973799649286, 5, 17, 2965166535938666678, 5, 3233980293450575878, 17, 3145204526294552582, 3360361768424001542, 17, 2424980957460164670, 2567940044261830662, 17, 3035433486409127114, 3017419788498306194, 1658450559062660498, 1342124989993711714, 1612508566829590466, 17, 2307121902050545670, 5, 2332873066690933278, 17, 51241637371237642, 5400043292702666, 617732019340035882, 499907864080058690] ++ tail) = some tail from by
      intro tail
      rfl) suffix1776
  | decide +kernel

theorem ok_root_7_9_8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_7.r.v).add T4_9.l.v).add T5_8.l.v) T1_3.l T2_10.r T3_7.r T4_9.l T5_8.l suffix1776 = some suffix1777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_7.r.v).add T4_9.l.v).add T5_8.l.v) T1_3.l T2_10.r T3_7.r T4_9.l T5_8.l ([1741146253945554866] ++ tail) = some tail from by
      intro tail
      rfl) suffix1777
  | decide +kernel

theorem ok_root_7_9_8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_7.r.v).add T4_9.l.v).add T5_8.r.v) T1_3.l T2_10.r T3_7.r T4_9.l T5_8.r suffix1777 = some suffix1778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_7.r.v).add T4_9.l.v).add T5_8.r.v) T1_3.l T2_10.r T3_7.r T4_9.l T5_8.r ([6714598395796510] ++ tail) = some tail from by
      intro tail
      rfl) suffix1778
  | decide +kernel

theorem ok_root_7_9_8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_7.r.v).add T4_9.r.v).add T5_8.l.v) T1_3.l T2_10.r T3_7.r T4_9.r T5_8.l suffix1778 = some suffix1787 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_7.r.v).add T4_9.r.v).add T5_8.l.v) T1_3.l T2_10.r T3_7.r T4_9.r T5_8.l ([0, 13, 1209405612088690514, 13, 13, 13, 124328373838555010, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1787
  | decide +kernel

theorem ok_root_7_9_8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_7.r.v).add T4_9.r.v).add T5_8.r.v) T1_3.l T2_10.r T3_7.r T4_9.r T5_8.r suffix1787 = some suffix1797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_7.r.v).add T4_9.r.v).add T5_8.r.v) T1_3.l T2_10.r T3_7.r T4_9.r T5_8.r ([0, 429790295655033210, 5712818677726122, 546083442821941874, 31718709620174030, 21, 21, 6126142115187218, 5694712885455674, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1797
  | decide +kernel

theorem ok_root_7_9_8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_7.l.v).add T4_9.l.v).add T5_8.l.v) T1_3.r T2_10.l T3_7.l T4_9.l T5_8.l suffix1797 = some suffix1831 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_7.l.v).add T4_9.l.v).add T5_8.l.v) T1_3.r T2_10.l T3_7.l T4_9.l T5_8.l ([0, 9, 9, 9, 9, 3952341957915690122, 0, 9, 9, 9, 4168083585443034070, 9, 9, 9, 3889265131904316134, 4042185037296906998, 9, 9, 9, 9, 9, 9, 9, 9, 4420829697709135146, 4609743099834791306, 9, 9, 9, 9, 9, 4258805913347655266, 4402727157880481642, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1831
  | decide +kernel

theorem ok_root_7_9_8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_7.l.v).add T4_9.l.v).add T5_8.r.v) T1_3.r T2_10.l T3_7.l T4_9.l T5_8.r suffix1831 = some suffix1839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_7.l.v).add T4_9.l.v).add T5_8.r.v) T1_3.r T2_10.l T3_7.l T4_9.l T5_8.r ([0, 4050699672521643770, 9, 4068854447742572146, 4293330200503949370, 9, 4609540257093966098, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1839
  | decide +kernel

theorem ok_root_7_9_8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_7.l.v).add T4_9.r.v).add T5_8.l.v) T1_3.r T2_10.l T3_7.l T4_9.r T5_8.l suffix1839 = some suffix1945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_7.l.v).add T4_9.r.v).add T5_8.l.v) T1_3.r T2_10.l T3_7.l T4_9.r T5_8.l ([0, 4392973939986089186, 4590604446340072922, 9, 0, 4492360977864495662, 4609181803435168358, 21, 21, 9, 9, 4563926871160963686, 4608540637932413694, 4429477760388501758, 4582336179029274870, 4608821602462351710, 4608452072275919350, 3655105155603317478, 3654937995476292374, 4474004626943434974, 4608620129095082254, 21, 21, 21, 9, 21, 4609708830625440842, 4609453563723785450, 21, 21, 9, 4231547396597310914, 4609260951669900650, 4608873777791313514, 0, 4608873802941821694, 4608548193124496302, 4608025238614680582, 17, 9, 4059496495688438914, 4608052360540521446, 17, 4609023370832884102, 4608653729036014158, 4608042916775740086, 17, 3708743636363776846, 3852506869049832326, 4608026298612138486, 4607375181964440358, 4609004903051355730, 4608696885403297514, 21, 21, 9, 9, 4608315045734836266, 4607848672734849314, 4609163103893652890, 4608828655042037330, 4608305812176152210, 4607918612552976218, 4402402475532592754, 4609154324292847434, 4608380990729856914, 4607839790868375738, 4608245832223687778, 4553146942789559930, 0, 9, 9, 9, 13, 3352784507876467638, 9, 9, 4132003119965472706, 0, 9, 9, 3797396206643775002, 9, 9, 3307300082657469506, 3324650479315469586, 9, 9, 9, 9, 9, 9, 9, 4311522565275773370, 4607708844533443726, 9, 9, 3716907850087442210, 3323973181161884202, 4609541619033630458, 4608384671105064578, 21, 4607575934458862402, 3952359807798307114, 3996885226949921738, 3387541133293788910] ++ tail) = some tail from by
      intro tail
      rfl) suffix1945
  | decide +kernel

theorem ok_root_7_9_8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_7.l.v).add T4_9.r.v).add T5_8.r.v) T1_3.r T2_10.l T3_7.l T4_9.r T5_8.r suffix1945 = some suffix1995 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_7.l.v).add T4_9.r.v).add T5_8.r.v) T1_3.r T2_10.l T3_7.l T4_9.r T5_8.r ([0, 17, 0, 17, 17, 17, 4608288476746019622, 17, 17, 4140244500783854510, 17, 17, 17, 4608547394293573770, 17, 4608494223382857458, 17, 17, 4608687848289175610, 4608252214470785250, 4607311759385045442, 17, 17, 17, 0, 17, 2938478660991399394, 3145213063493924418, 3481344080597898778, 17, 9, 1947054768822872170, 2000372286761109906, 3519494647018465778, 3888208853416876834, 4192858134736997758, 17, 1, 2352131482725027838, 1, 3017418751788367102, 2612095667146550266, 17, 4608199283574229738, 4517115208357588334, 3859591076660046950, 3959826625849184254, 1, 2828434557740220414, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1995
  | decide +kernel

theorem ok_root_7_9_8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_7.r.v).add T4_9.l.v).add T5_8.l.v) T1_3.r T2_10.l T3_7.r T4_9.l T5_8.l suffix1995 = some suffix1996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_7.r.v).add T4_9.l.v).add T5_8.l.v) T1_3.r T2_10.l T3_7.r T4_9.l T5_8.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1996
  | decide +kernel

theorem ok_root_7_9_8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_7.r.v).add T4_9.l.v).add T5_8.r.v) T1_3.r T2_10.l T3_7.r T4_9.l T5_8.r suffix1996 = some suffix1997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_7.r.v).add T4_9.l.v).add T5_8.r.v) T1_3.r T2_10.l T3_7.r T4_9.l T5_8.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1997
  | decide +kernel

theorem ok_root_7_9_8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_7.r.v).add T4_9.r.v).add T5_8.l.v) T1_3.r T2_10.l T3_7.r T4_9.r T5_8.l suffix1997 = some suffix2000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_7.r.v).add T4_9.r.v).add T5_8.l.v) T1_3.r T2_10.l T3_7.r T4_9.r T5_8.l ([0, 9, 1874953195245001750] ++ tail) = some tail from by
      intro tail
      rfl) suffix2000
  | decide +kernel

theorem ok_root_7_9_8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_7.r.v).add T4_9.r.v).add T5_8.r.v) T1_3.r T2_10.l T3_7.r T4_9.r T5_8.r suffix2000 = some suffix2006 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_7.r.v).add T4_9.r.v).add T5_8.r.v) T1_3.r T2_10.l T3_7.r T4_9.r T5_8.r ([0, 9, 1496029747353579510, 1162368505913429894, 1197965513210908606, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2006
  | decide +kernel

theorem ok_root_7_9_8_b24_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_3.r.l T2_10.r.l T3_7.l.l T4_9.l.l T5_8.l.l suffix2007 = some suffix2008 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_3.r.l T2_10.r.l T3_7.l.l T4_9.l.l T5_8.l.l ([3556614116622955610] ++ tail) = some tail from by
      intro tail
      rfl) suffix2008
  | decide +kernel

theorem ok_root_7_9_8_b24_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_3.r.l T2_10.r.l T3_7.l.l T4_9.l.l T5_8.l.r suffix2008 = some suffix2009 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_3.r.l T2_10.r.l T3_7.l.l T4_9.l.l T5_8.l.r ([3475549005502911746] ++ tail) = some tail from by
      intro tail
      rfl) suffix2009
  | decide +kernel

theorem ok_root_7_9_8_b24_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_3.r.l T2_10.r.l T3_7.l.l T4_9.l.r T5_8.l.l suffix2009 = some suffix2040 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_3.r.l T2_10.r.l T3_7.l.l T4_9.l.r T5_8.l.l ([0, 9, 3227895650707788606, 3619498038473912766, 3628417173719380430, 9, 9, 3002566616794043262, 3038968955708879438, 2984916852418400870, 3408048895752188046, 3371967219096064134, 9, 9, 2804667932682277478, 2687556681465279118, 9, 3538806056932324602, 4025005949796275142, 4096984155658859530, 9, 9, 3354040154450789786, 3327374592295810066, 3300361601646187594, 3809083942233117382, 3836070115107279606, 17, 9, 3129128703027545210, 3039065334774609114] ++ tail) = some tail from by
      intro tail
      rfl) suffix2040
  | decide +kernel

theorem ok_root_7_9_8_b24_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_3.r.l T2_10.r.l T3_7.l.l T4_9.l.r T5_8.l.r suffix2040 = some suffix2073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_3.r.l T2_10.r.l T3_7.l.l T4_9.l.r T5_8.l.r ([0, 3245865931313345366, 3308837006640665446, 3691344277171565014, 3826258562967876046, 9, 9, 2966458560448746414, 2984358472310174678, 2966884724284076654, 3002851768263447158, 3380877515298918510, 3344602221760213278, 2417525000869803014, 2390476868797781018, 2588429016662413998, 2561319303349375686, 3583797857992693042, 3682810817104344426, 4231968707120092234, 4474969182109848722, 9, 9, 3353969579548325378, 3425912549499246194, 3309359764289909890, 3390389076857951410, 3926062607810286374, 4133091408846197582, 2687942558506857970, 2678926322641090114, 2975988319784301890, 2984933628560553386] ++ tail) = some tail from by
      intro tail
      rfl) suffix2073
  | decide +kernel

theorem ok_root_7_9_8_b24_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_3.r.l T2_10.r.l T3_7.l.r T4_9.l.l T5_8.l.l suffix2073 = some suffix2073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_3.r.l T2_10.r.l T3_7.l.r T4_9.l.l T5_8.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2073
  | decide +kernel

theorem ok_root_7_9_8_b24_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_3.r.l T2_10.r.l T3_7.l.r T4_9.l.l T5_8.l.r suffix2073 = some suffix2074 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_3.r.l T2_10.r.l T3_7.l.r T4_9.l.l T5_8.l.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2074
  | decide +kernel

theorem ok_root_7_9_8_b24_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_3.r.l T2_10.r.l T3_7.l.r T4_9.l.r T5_8.l.l suffix2074 = some suffix2075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_3.r.l T2_10.r.l T3_7.l.r T4_9.l.r T5_8.l.l ([1881961953654462914] ++ tail) = some tail from by
      intro tail
      rfl) suffix2075
  | decide +kernel

theorem ok_root_7_9_8_b24_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_3.r.l T2_10.r.l T3_7.l.r T4_9.l.r T5_8.l.r suffix2075 = some suffix2095 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_3.r.l T2_10.r.l T3_7.l.r T4_9.l.r T5_8.l.r ([0, 9, 9, 9, 9, 9, 9, 1958079249566250106, 1840950371803485370, 9, 9, 9, 9, 9, 9, 9, 2219533536873953002, 2102430927131178874, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2095
  | decide +kernel

theorem ok_root_7_9_8_b24_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_3.r.l T2_10.r.r T3_7.l.l T4_9.l.l T5_8.l.l suffix2095 = some suffix2096 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_3.r.l T2_10.r.r T3_7.l.l T4_9.l.l T5_8.l.l ([3282479367870452390] ++ tail) = some tail from by
      intro tail
      rfl) suffix2096
  | decide +kernel

theorem ok_root_7_9_8_b24_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_3.r.l T2_10.r.r T3_7.l.l T4_9.l.l T5_8.l.r suffix2096 = some suffix2097 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_3.r.l T2_10.r.r T3_7.l.l T4_9.l.l T5_8.l.r ([3003422827115041598] ++ tail) = some tail from by
      intro tail
      rfl) suffix2097
  | decide +kernel

theorem ok_root_7_9_8_b24_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_3.r.l T2_10.r.r T3_7.l.l T4_9.l.r T5_8.l.l suffix2097 = some suffix2128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_3.r.l T2_10.r.r T3_7.l.l T4_9.l.r T5_8.l.l ([0, 2768981831104205126, 2660921725247328590, 3011851039251402758, 2903720581855408134, 17, 2138548380865458958, 2462649671038226750, 2255501637415752022, 17, 2228866689804505094, 2588530421418881030, 2426383182568452102, 17, 17, 1697345885479702534, 17, 2967376824456729446, 3503138423713411438, 3453616179480449414, 17, 17, 2778129587458118534, 2598038215712855006, 17, 17, 3057563853483667462, 2886497230254764038, 17, 17, 2003968020186624638] ++ tail) = some tail from by
      intro tail
      rfl) suffix2128
  | decide +kernel

theorem ok_root_7_9_8_b24_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_3.r.l T2_10.r.r T3_7.l.l T4_9.l.r T5_8.l.r suffix2128 = some suffix2161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_3.r.l T2_10.r.r T3_7.l.l T4_9.l.r T5_8.l.r ([0, 2588863993770635598, 5, 2840595291491438598, 2795365583787389070, 2003475464747438894, 1922410525426062150, 2075348770328793438, 1976128660800795086, 2102642600509960358, 5, 2291231127450177542, 2228088227753840646, 1454362031938253334, 5, 1436110624416329798, 1354816896767095094, 2922375763447214990, 2949405835182158766, 3462614239045104014, 3408306834593804894, 2264912168459121994, 2192889501095450002, 2435952377664631858, 2336881646948365450, 2400336670600647254, 2337136493337768678, 2724332175938809926, 2606912847103390078, 1706826677817586786, 1562746425056244922, 1688838985414873790, 1463605909811884870] ++ tail) = some tail from by
      intro tail
      rfl) suffix2161
  | decide +kernel

theorem ok_root_7_9_8_b24_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_3.r.l T2_10.r.r T3_7.l.r T4_9.l.l T5_8.l.l suffix2161 = some suffix2161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_3.r.l T2_10.r.r T3_7.l.r T4_9.l.l T5_8.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2161
  | decide +kernel

theorem ok_root_7_9_8_b24_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_3.r.l T2_10.r.r T3_7.l.r T4_9.l.l T5_8.l.r suffix2161 = some suffix2161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_3.r.l T2_10.r.r T3_7.l.r T4_9.l.l T5_8.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2161
  | decide +kernel

theorem ok_root_7_9_8_b24_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_3.r.l T2_10.r.r T3_7.l.r T4_9.l.r T5_8.l.l suffix2161 = some suffix2162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_3.r.l T2_10.r.r T3_7.l.r T4_9.l.r T5_8.l.l ([1256502604442257138] ++ tail) = some tail from by
      intro tail
      rfl) suffix2162
  | decide +kernel

theorem ok_root_7_9_8_b24_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_3.r.l T2_10.r.r T3_7.l.r T4_9.l.r T5_8.l.r suffix2162 = some suffix2163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_3.r.l T2_10.r.r T3_7.l.r T4_9.l.r T5_8.l.r ([108084282525141134] ++ tail) = some tail from by
      intro tail
      rfl) suffix2163
  | decide +kernel

theorem ok_root_7_9_8_b24_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_3.r.r T2_10.r.l T3_7.l.l T4_9.l.l T5_8.l.l suffix2163 = some suffix2164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_3.r.r T2_10.r.l T3_7.l.l T4_9.l.l T5_8.l.l ([3818090398458353162] ++ tail) = some tail from by
      intro tail
      rfl) suffix2164
  | decide +kernel

theorem ok_root_7_9_8_b24_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_3.r.r T2_10.r.l T3_7.l.l T4_9.l.l T5_8.l.r suffix2164 = some suffix2165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_3.r.r T2_10.r.l T3_7.l.l T4_9.l.l T5_8.l.r ([3836157023770384122] ++ tail) = some tail from by
      intro tail
      rfl) suffix2165
  | decide +kernel

theorem ok_root_7_9_8_b24_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_3.r.r T2_10.r.l T3_7.l.l T4_9.l.r T5_8.l.l suffix2165 = some suffix2186 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_3.r.r T2_10.r.l T3_7.l.l T4_9.l.r T5_8.l.l ([0, 9, 9, 4610732342437856850, 4610582508376614674, 9, 9, 9, 3710426013707994650, 3737491256930014866, 4412899405668795762, 4566030090876380698, 17, 9, 3584307971257558794, 3557338793569298386, 4322162621917694426, 13, 4376702796399929562, 4079174950284487034, 3773396368150678258] ++ tail) = some tail from by
      intro tail
      rfl) suffix2186
  | decide +kernel

theorem ok_root_7_9_8_b24_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_3.r.r T2_10.r.l T3_7.l.l T4_9.l.r T5_8.l.r suffix2186 = some suffix2215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_3.r.r T2_10.r.l T3_7.l.l T4_9.l.r T5_8.l.r ([0, 4088463821011769242, 13, 4610375499752679378, 4438921960452016250, 9, 9, 3971282510287620410, 4052179739852163626, 3809574818340386578, 13, 4349531664753272602, 4069899470008870890, 3075550201485715554, 3102597775212312834, 3575387878234826954, 3521106827702839738, 4105743549480340026, 13, 3844904206668311450, 3673485946157763538, 13, 13, 3853726688376621546, 13, 9, 13, 3511853338622659418, 3344925483608329114] ++ tail) = some tail from by
      intro tail
      rfl) suffix2215
  | decide +kernel

theorem ok_root_7_9_8_b24_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_3.r.r T2_10.r.l T3_7.l.r T4_9.l.l T5_8.l.l suffix2215 = some suffix2215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_3.r.r T2_10.r.l T3_7.l.r T4_9.l.l T5_8.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2215
  | decide +kernel

theorem ok_root_7_9_8_b24_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_3.r.r T2_10.r.l T3_7.l.r T4_9.l.l T5_8.l.r suffix2215 = some suffix2215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_3.r.r T2_10.r.l T3_7.l.r T4_9.l.l T5_8.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2215
  | decide +kernel

theorem ok_root_7_9_8_b24_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_3.r.r T2_10.r.l T3_7.l.r T4_9.l.r T5_8.l.l suffix2215 = some suffix2216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_3.r.r T2_10.r.l T3_7.l.r T4_9.l.r T5_8.l.l ([3327128439129221122] ++ tail) = some tail from by
      intro tail
      rfl) suffix2216
  | decide +kernel

theorem ok_root_7_9_8_b24_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_3.r.r T2_10.r.l T3_7.l.r T4_9.l.r T5_8.l.r suffix2216 = some suffix2227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_3.r.r T2_10.r.l T3_7.l.r T4_9.l.r T5_8.l.r ([0, 9, 9, 9, 9, 2616245007281588778, 2526225318846073706, 9, 9, 9, 2850035299581308270] ++ tail) = some tail from by
      intro tail
      rfl) suffix2227
  | decide +kernel

theorem ok_root_7_9_8_b24_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_3.r.r T2_10.r.r T3_7.l.l T4_9.l.l T5_8.l.l suffix2227 = some suffix2228 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_3.r.r T2_10.r.r T3_7.l.l T4_9.l.l T5_8.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2228
  | decide +kernel

theorem ok_root_7_9_8_b24_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_3.r.r T2_10.r.r T3_7.l.l T4_9.l.l T5_8.l.r suffix2228 = some suffix2229 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_3.r.r T2_10.r.r T3_7.l.l T4_9.l.l T5_8.l.r ([3318998998298596938] ++ tail) = some tail from by
      intro tail
      rfl) suffix2229
  | decide +kernel

theorem ok_root_7_9_8_b24_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_3.r.r T2_10.r.r T3_7.l.l T4_9.l.r T5_8.l.l suffix2229 = some suffix2254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_3.r.r T2_10.r.r T3_7.l.l T4_9.l.r T5_8.l.l ([0, 17, 3391030830870771154, 4079976226900280402, 4143122846130975962, 17, 17, 3093863976395360010, 17, 17, 3400214132642927574, 17, 17, 17, 17, 17, 17, 3845278040731027698, 17, 17, 3417981433487018650, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2254
  | decide +kernel

theorem ok_root_7_9_8_b24_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_3.r.r T2_10.r.r T3_7.l.l T4_9.l.r T5_8.l.r suffix2254 = some suffix2287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_3.r.r T2_10.r.r T3_7.l.l T4_9.l.r T5_8.l.r ([0, 3400125535789405770, 13, 3962697085789279738, 3664949337541097242, 2625550938692261866, 2580558502027384978, 2985882623092410370, 2886635841943337242, 2769709987259610522, 2733680778041415202, 3292127234956276874, 3138626315414255034, 17, 1950055018421016554, 2184242473980585754, 2004098016624105482, 13, 13, 3601775797928626570, 13, 2931583877579786898, 13, 3147378428183874338, 2975898595068300146, 17, 13, 3282389660292344066, 13, 17, 13, 2652475050361473762, 2489905659531930442] ++ tail) = some tail from by
      intro tail
      rfl) suffix2287
  | decide +kernel

theorem ok_root_7_9_8_b24_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_3.r.r T2_10.r.r T3_7.l.r T4_9.l.l T5_8.l.l suffix2287 = some suffix2287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_3.r.r T2_10.r.r T3_7.l.r T4_9.l.l T5_8.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2287
  | decide +kernel

theorem ok_root_7_9_8_b24_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_3.r.r T2_10.r.r T3_7.l.r T4_9.l.l T5_8.l.r suffix2287 = some suffix2287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_3.r.r T2_10.r.r T3_7.l.r T4_9.l.l T5_8.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2287
  | decide +kernel

theorem ok_root_7_9_8_b24_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_3.r.r T2_10.r.r T3_7.l.r T4_9.l.r T5_8.l.l suffix2287 = some suffix2288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_3.r.r T2_10.r.r T3_7.l.r T4_9.l.r T5_8.l.l ([2634603076222363634] ++ tail) = some tail from by
      intro tail
      rfl) suffix2288
  | decide +kernel

theorem ok_root_7_9_8_b24_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_3.r.r T2_10.r.r T3_7.l.r T4_9.l.r T5_8.l.r suffix2288 = some suffix2289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_3.r.r T2_10.r.r T3_7.l.r T4_9.l.r T5_8.l.r ([1787925517818112746] ++ tail) = some tail from by
      intro tail
      rfl) suffix2289
  | decide +kernel

theorem ok_root_7_9_8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_7.l.v).add T4_9.l.v).add T5_8.l.v) T1_3.r T2_10.r T3_7.l T4_9.l T5_8.l suffix2006 = some suffix2289 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_3.r T2_10.r T3_7.l T4_9.l T5_8.l suffix2007 = some suffix2289
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2163)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2095)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2073)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2009)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2008)
            · exact ok_root_7_9_8_b24_b0
            · exact ok_root_7_9_8_b24_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2040)
            · exact ok_root_7_9_8_b24_b2
            · exact ok_root_7_9_8_b24_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2074)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2073)
            · exact ok_root_7_9_8_b24_b4
            · exact ok_root_7_9_8_b24_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2075)
            · exact ok_root_7_9_8_b24_b6
            · exact ok_root_7_9_8_b24_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2161)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2097)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2096)
            · exact ok_root_7_9_8_b24_b8
            · exact ok_root_7_9_8_b24_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2128)
            · exact ok_root_7_9_8_b24_b10
            · exact ok_root_7_9_8_b24_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2161)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2161)
            · exact ok_root_7_9_8_b24_b12
            · exact ok_root_7_9_8_b24_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2162)
            · exact ok_root_7_9_8_b24_b14
            · exact ok_root_7_9_8_b24_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2227)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2215)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2165)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2164)
            · exact ok_root_7_9_8_b24_b16
            · exact ok_root_7_9_8_b24_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2186)
            · exact ok_root_7_9_8_b24_b18
            · exact ok_root_7_9_8_b24_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2215)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2215)
            · exact ok_root_7_9_8_b24_b20
            · exact ok_root_7_9_8_b24_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2216)
            · exact ok_root_7_9_8_b24_b22
            · exact ok_root_7_9_8_b24_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2287)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2229)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2228)
            · exact ok_root_7_9_8_b24_b24
            · exact ok_root_7_9_8_b24_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2254)
            · exact ok_root_7_9_8_b24_b26
            · exact ok_root_7_9_8_b24_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2287)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2287)
            · exact ok_root_7_9_8_b24_b28
            · exact ok_root_7_9_8_b24_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2288)
            · exact ok_root_7_9_8_b24_b30
            · exact ok_root_7_9_8_b24_b31

theorem ok_root_7_9_8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_7.l.v).add T4_9.l.v).add T5_8.r.v) T1_3.r T2_10.r T3_7.l T4_9.l T5_8.r suffix2289 = some suffix2419 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_7.l.v).add T4_9.l.v).add T5_8.r.v) T1_3.r T2_10.r T3_7.l T4_9.l T5_8.r ([0, 3416948957047911922, 0, 5, 3880020060407853662, 5, 5, 3092268752528282606, 5, 3371342112879538654, 5, 2606152774852801302, 5, 3871847325827306914, 4609742584606913834, 4609346580418139618, 3128916608953022202, 3601359055848232674, 3925327476913157970, 3547935512431908058, 4159734457126876194, 4240385576718562546, 2750939635566384770, 5, 3119900446101935642, 3317719759436379818, 3451561257545496498, 0, 2326938625859106210, 5, 9, 1795826259980948722, 5, 9, 2642400786884253794, 2795338121254156522, 9, 9, 2075347456068319242, 2174285489475598490, 9, 1291853259869551114, 2145931404037323562, 5, 0, 5, 2011888910971433622, 5, 5, 5, 3407923925751952222, 5, 2210903564597720530, 2354675739598517546, 2507371186099320298, 5, 2624566296905249406, 5, 5, 1499247335543141450, 5, 5, 0, 1071133997200831494, 5, 21, 21, 1508448039700330362, 1247195444056618858, 1274093424131176450, 450225951175137602, 324116021918628338, 21, 369292944961459874, 378132597709993770, 21, 21, 376544311216438082, 13, 0, 13, 4258452520271882482, 13, 9, 3871600348656044674, 3790166119850707626, 13, 3898410840812775546, 13, 13, 3371999857365322274, 3344564843619101266, 13, 1, 13, 13, 13, 3388914744989612658, 2885611380263673086, 2605640252889652718, 13, 0, 13, 13, 3520416335453472730, 13, 13, 13, 2795948123479882154, 2831479941666654706, 13, 5, 3020952183453759194, 13, 1923032999859230834, 5, 1958938299765963010, 2138396190112422258, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 1062290965817822678, 1236932995473911230] ++ tail) = some tail from by
      intro tail
      rfl) suffix2419
  | decide +kernel


end MUB6Joint.Seed0Native.Slab03_10
