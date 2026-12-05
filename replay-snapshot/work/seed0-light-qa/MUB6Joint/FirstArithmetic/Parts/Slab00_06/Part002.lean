import MUB6Joint.FirstArithmetic.Parts.Slab00_06.Part001

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab00_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_5_5_3_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_3.l.v) T1_0.r T2_6.r T3_5.r T4_5.l T5_3.l suffix1943 = some suffix1943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_3.l.v) T1_0.r T2_6.r T3_5.r T4_5.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1943
  | decide +kernel

theorem ok_root_5_5_3_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_3.r.v) T1_0.r T2_6.r T3_5.r T4_5.l T5_3.r suffix1943 = some suffix1943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_3.r.v) T1_0.r T2_6.r T3_5.r T4_5.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1943
  | decide +kernel

theorem ok_root_5_5_3_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_3.l.v) T1_0.r T2_6.r T3_5.r T4_5.r T5_3.l suffix1943 = some suffix1947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_3.l.v) T1_0.r T2_6.r T3_5.r T4_5.r T5_3.l ([0, 9, 3737659039826830810, 3101957554501535546] ++ tail) = some tail from by
      intro tail
      rfl) suffix1947
  | decide +kernel

theorem ok_root_5_5_3_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_3.r.v) T1_0.r T2_6.r T3_5.r T4_5.r T5_3.r suffix1947 = some suffix1950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_3.r.v) T1_0.r T2_6.r T3_5.r T4_5.r T5_3.r ([0, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1950
  | decide +kernel

theorem ok_root_5_5_3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_6.v).add T3_5.v).add T4_5.v).add T5_3.v) T1_0 T2_6 T3_5 T4_5 T5_3 suffix698 = some suffix1950 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_0 T2_6 T3_5 T4_5 T5_3 suffix699 = some suffix1950
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1797)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1764)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix818)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix703)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix703)
            · exact ok_root_5_5_3_b0
            · exact ok_root_5_5_3_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix811)
            · exact ok_root_5_5_3_b2
            · exact ok_root_5_5_3_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix820)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix819)
            · exact ok_root_5_5_3_b4
            · exact ok_root_5_5_3_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1669)
            · exact ok_root_5_5_3_b6
            · exact ok_root_5_5_3_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1772)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1764)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1764)
            · exact ok_root_5_5_3_b8
            · exact ok_root_5_5_3_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1769)
            · exact ok_root_5_5_3_b10
            · exact ok_root_5_5_3_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1773)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1773)
            · exact ok_root_5_5_3_b12
            · exact ok_root_5_5_3_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1789)
            · exact ok_root_5_5_3_b14
            · exact ok_root_5_5_3_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1943)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1799)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1797)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1797)
            · exact ok_root_5_5_3_b16
            · exact ok_root_5_5_3_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1798)
            · exact ok_root_5_5_3_b18
            · exact ok_root_5_5_3_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1801)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1800)
            · exact ok_root_5_5_3_b20
            · exact ok_root_5_5_3_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1923)
            · exact ok_root_5_5_3_b22
            · exact ok_root_5_5_3_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1943)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1943)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1943)
            · exact ok_root_5_5_3_b24
            · exact ok_root_5_5_3_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1943)
            · exact ok_root_5_5_3_b26
            · exact ok_root_5_5_3_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1943)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1943)
            · exact ok_root_5_5_3_b28
            · exact ok_root_5_5_3_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1947)
            · exact ok_root_5_5_3_b30
            · exact ok_root_5_5_3_b31

theorem ok_root_5_5_4 : run_root_5_5 T5_4 suffix1950 = some suffix1953 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_4 ([0, 1034151592861616610, 2065563619351570154] ++ tail) = some tail from by
      intro tail
      rfl) suffix1953
  | decide +kernel

theorem ok_root_5_5_5 : run_root_5_5 T5_5 suffix1953 = some suffix1953 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1953
  | decide +kernel

theorem ok_root_5_5_6 : run_root_5_5 T5_6 suffix1953 = some suffix1953 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1953
  | decide +kernel

theorem ok_root_5_5_7 : run_root_5_5 T5_7 suffix1953 = some suffix1953 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1953
  | decide +kernel

theorem ok_root_5_5_8 : run_root_5_5 T5_8 suffix1953 = some suffix1953 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1953
  | decide +kernel

theorem ok_root_5_5_9 : run_root_5_5 T5_9 suffix1953 = some suffix1953 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1953
  | decide +kernel

theorem ok_root_5_5_10 : run_root_5_5 T5_10 suffix1953 = some suffix1953 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1953
  | decide +kernel

theorem ok_root_5_5_11 : run_root_5_5 T5_11 suffix1953 = some suffix1953 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1953
  | decide +kernel

theorem ok_root_5_5 : run_root_5 T4_5 suffix96 = some suffix1953 := by
  have h12 : allH [] run_root_5_5 suffix1953 = some suffix1953 := rfl
  have h11 := prepend (f := run_root_5_5) ok_root_5_5_11 h12
  have h10 := prepend (f := run_root_5_5) ok_root_5_5_10 h11
  have h9 := prepend (f := run_root_5_5) ok_root_5_5_9 h10
  have h8 := prepend (f := run_root_5_5) ok_root_5_5_8 h9
  have h7 := prepend (f := run_root_5_5) ok_root_5_5_7 h8
  have h6 := prepend (f := run_root_5_5) ok_root_5_5_6 h7
  have h5 := prepend (f := run_root_5_5) ok_root_5_5_5 h6
  have h4 := prepend (f := run_root_5_5) ok_root_5_5_4 h5
  have h3 := prepend (f := run_root_5_5) ok_root_5_5_3 h4
  have h2 := prepend (f := run_root_5_5) ok_root_5_5_2 h3
  have h1 := prepend (f := run_root_5_5) ok_root_5_5_1 h2
  have h0 := prepend (f := run_root_5_5) ok_root_5_5_0 h1
  exact h0

noncomputable def run_root_5_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_6.v).add T3_5.v).add T4_6.v).add v.v) T1_0 T2_6 T3_5 T4_6 v

theorem ok_root_5_6_0 : run_root_5_6 T5_0 suffix1953 = some suffix1953 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_6 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1953
  | decide +kernel

theorem ok_root_5_6_1 : run_root_5_6 T5_1 suffix1953 = some suffix1953 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_6 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1953
  | decide +kernel

theorem ok_root_5_6_2 : run_root_5_6 T5_2 suffix1953 = some suffix2103 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_6 T5_2 ([0, 0, 4156829089760638106, 3976685722453149178, 4346781129286611462, 4194840106405085558, 0, 4292658539545436166, 0, 4219881138172371414, 3940658115751273506, 3441593972166590470, 3432165127415587094, 17, 3950737480293068806, 4193466212458397702, 17, 3163280301252820998, 3208070397721837574, 3433013210912186374, 4607339921065944498, 4481089889841391474, 4607419722614653310, 4238080761490379906, 4130143903914501014, 21, 4607902621236765722, 4041236014732722182, 4401062872686542854, 21, 4337810554419724294, 4301209814356434950, 3415824559446376454, 0, 2703825793487364102, 2631416974471806982, 3081561535564554246, 9, 9, 1, 2596126064935927814, 1, 1, 3460096683026640902, 3342726453803823654, 3671515408375144454, 3572286889057415646, 2641197705968168966, 2550853782271602734, 3054931484416266334, 3154651299805593606, 171, 1, 3464846340404338694, 2605599122238963718, 2533453945340870662, 1, 3554988521600655366, 3699427657074606086, 0, 3591218583917965318, 3699111761349595142, 1, 3046547127014522886, 1, 3465443146404032518, 4608645336644694326, 3627590299765829638, 3771538696838385670, 3825248156370305030, 4303059787882369030, 3501770873154998278, 0, 1, 1, 3037874119282171910, 1, 1, 1, 4608539029587772498, 0, 4607542127391648346, 4607876422769301146, 4607604173205674138, 4607463822373647978, 21, 4608408289328047386, 4607973101731814250, 4609638808563494926, 0, 4563140173520441982, 3887688086930331162, 4382829268473319902, 4076593289753900146, 3334637982798844134, 3001248395898655858, 3716969391146250246, 5, 4131835721555992582, 4608839878758793270, 21, 4518337341493092358, 3119062281935749126, 4132385018943844358, 3352801321124741126, 3501244693798354950, 4608434949190588306, 4059039843743701362, 5, 5, 5, 5, 5, 21, 183, 4222576166043463686, 4285389731849572910, 21, 4608937237344923758, 4609007151149854734, 0, 4609128932865679878, 4456595359572668422, 3871531841490001926, 0, 3655007567231074310, 3844053584751181830, 3897631197326794758, 2993251170273116166, 3011239489682235398, 1, 3529144151498199046, 1, 1, 4609656501053973214, 3664489592534622214, 3916700405603360774, 3979074231368155142, 4610236415751884822, 3538582170483089414, 3853061325472980998, 3987253660173202070, 0, 3461220961724198918, 3592564076786049030, 0, 4609972647046976754, 4006438232706258770, 4610689827691557742, 4611437297573257550] ++ tail) = some tail from by
      intro tail
      rfl) suffix2103
  | decide +kernel

theorem ok_root_5_6_3_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_5.l.v).add T4_6.l.v).add T5_3.l.v) T1_0.l T2_6.l T3_5.l T4_6.l T5_3.l suffix2104 = some suffix2115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_5.l.v).add T4_6.l.v).add T5_3.l.v) T1_0.l T2_6.l T3_5.l T4_6.l T5_3.l ([0, 3751506234372552498, 3517319431144519714, 17, 4031600116165923726, 3509477353060848970, 17, 4175442608176753074, 3626346600049723858, 3744138985835816714, 3433469965362915210] ++ tail) = some tail from by
      intro tail
      rfl) suffix2115
  | decide +kernel

theorem ok_root_5_6_3_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_5.l.v).add T4_6.l.v).add T5_3.r.v) T1_0.l T2_6.l T3_5.l T4_6.l T5_3.r suffix2115 = some suffix2118 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_5.l.v).add T4_6.l.v).add T5_3.r.v) T1_0.l T2_6.l T3_5.l T4_6.l T5_3.r ([0, 3234933749191104058, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2118
  | decide +kernel

theorem ok_root_5_6_3_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_5.l.v).add T4_6.r.v).add T5_3.l.v) T1_0.l T2_6.l T3_5.l T4_6.r T5_3.l suffix2118 = some suffix2118 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_5.l.v).add T4_6.r.v).add T5_3.l.v) T1_0.l T2_6.l T3_5.l T4_6.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2118
  | decide +kernel

theorem ok_root_5_6_3_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_5.l.v).add T4_6.r.v).add T5_3.r.v) T1_0.l T2_6.l T3_5.l T4_6.r T5_3.r suffix2118 = some suffix2118 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_5.l.v).add T4_6.r.v).add T5_3.r.v) T1_0.l T2_6.l T3_5.l T4_6.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2118
  | decide +kernel

theorem ok_root_5_6_3_b4_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.l.v).add T3_5.r.l.v).add T4_6.l.l.v).add T5_3.l.l.v) T1_0.l.l T2_6.l.l T3_5.r.l T4_6.l.l T5_3.l.l suffix2119 = some suffix2147 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.l.v).add T3_5.r.l.v).add T4_6.l.l.v).add T5_3.l.l.v) T1_0.l.l T2_6.l.l T3_5.r.l T4_6.l.l T5_3.l.l ([0, 17, 17, 3143925954944172974, 2891680395170088338, 17, 4436054340195475550, 4048744840843403982, 17, 17, 3234731879599316998, 3171273007530549398, 3518260975874777094, 3490984600549769422, 4219881223047366898, 17, 3841807974570587882, 3544561602936871066, 3904963922436765034, 17, 4607639107561399682, 4607331613379069666, 4607490003828843538, 17, 4562691777435189558, 171, 4319567766561268078, 4049316604437750638] ++ tail) = some tail from by
      intro tail
      rfl) suffix2147
  | decide +kernel

theorem ok_root_5_6_3_b4_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.l.v).add T3_5.r.l.v).add T4_6.l.l.v).add T5_3.l.r.v) T1_0.l.l T2_6.l.l T3_5.r.l T4_6.l.l T5_3.l.r suffix2147 = some suffix2166 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.l.v).add T3_5.r.l.v).add T4_6.l.l.v).add T5_3.l.r.v) T1_0.l.l T2_6.l.l T3_5.r.l T4_6.l.l T5_3.l.r ([0, 17, 13, 3706480082335376554, 3422762101807588874, 17, 2873965063195296462, 2603687512734180458, 13, 17, 3296819642832230874, 13, 4409032681105532978, 4093780732909111602, 17, 3670935070524007978, 3360133919559952282, 3833091045665129698, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2166
  | decide +kernel

theorem ok_root_5_6_3_b4_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.l.v).add T3_5.r.l.v).add T4_6.l.r.v).add T5_3.l.l.v) T1_0.l.l T2_6.l.l T3_5.r.l T4_6.l.r T5_3.l.l suffix2166 = some suffix2167 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.l.v).add T3_5.r.l.v).add T4_6.l.r.v).add T5_3.l.l.v) T1_0.l.l T2_6.l.l T3_5.r.l T4_6.l.r T5_3.l.l ([4156884026283770246] ++ tail) = some tail from by
      intro tail
      rfl) suffix2167
  | decide +kernel

theorem ok_root_5_6_3_b4_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.l.v).add T3_5.r.l.v).add T4_6.l.r.v).add T5_3.l.r.v) T1_0.l.l T2_6.l.l T3_5.r.l T4_6.l.r T5_3.l.r suffix2167 = some suffix2168 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.l.v).add T3_5.r.l.v).add T4_6.l.r.v).add T5_3.l.r.v) T1_0.l.l T2_6.l.l T3_5.r.l T4_6.l.r T5_3.l.r ([3643631997959955430] ++ tail) = some tail from by
      intro tail
      rfl) suffix2168
  | decide +kernel

theorem ok_root_5_6_3_b4_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.l.v).add T3_5.r.r.v).add T4_6.l.l.v).add T5_3.l.l.v) T1_0.l.l T2_6.l.l T3_5.r.r T4_6.l.l T5_3.l.l suffix2168 = some suffix2198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.l.v).add T3_5.r.r.v).add T4_6.l.l.v).add T5_3.l.l.v) T1_0.l.l T2_6.l.l T3_5.r.r T4_6.l.l T5_3.l.l ([0, 2433060902028661230, 2216782566597227526, 2955328924786221470, 1821226593478774958, 1604886754165961382, 2487846542151581702, 2307421588961558534, 2910894867756302342, 2883609799551680518, 2001915024986980358, 1731549909067980806, 1, 2370726941706321926, 3045418509397218522, 2811134571549374162, 3387586527634322406, 3216370576839529842, 2334522670164546326, 2136214752752358714, 2892696344546726534, 13, 171, 171, 3599638219598594054, 3450874416493601222, 2407204107683446790, 2172771315261296646, 2911202868660133894, 2856922633936650318] ++ tail) = some tail from by
      intro tail
      rfl) suffix2198
  | decide +kernel

theorem ok_root_5_6_3_b4_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.l.v).add T3_5.r.r.v).add T4_6.l.l.v).add T5_3.l.r.v) T1_0.l.l T2_6.l.l T3_5.r.r T4_6.l.l T5_3.l.r suffix2198 = some suffix2212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.l.v).add T3_5.r.r.v).add T4_6.l.l.v).add T5_3.l.r.v) T1_0.l.l T2_6.l.l T3_5.r.r T4_6.l.l T5_3.l.r ([0, 13, 2045958041636847902, 13, 13, 1335022534052659206, 2585857832989907018, 13, 191, 2496058518689711602, 3243612076468675446, 1920367425712239246, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2212
  | decide +kernel

theorem ok_root_5_6_3_b4_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.l.v).add T3_5.r.r.v).add T4_6.l.r.v).add T5_3.l.l.v) T1_0.l.l T2_6.l.l T3_5.r.r T4_6.l.r T5_3.l.l suffix2212 = some suffix2213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.l.v).add T3_5.r.r.v).add T4_6.l.r.v).add T5_3.l.l.v) T1_0.l.l T2_6.l.l T3_5.r.r T4_6.l.r T5_3.l.l ([3536702122602430470] ++ tail) = some tail from by
      intro tail
      rfl) suffix2213
  | decide +kernel

theorem ok_root_5_6_3_b4_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.l.v).add T3_5.r.r.v).add T4_6.l.r.v).add T5_3.l.r.v) T1_0.l.l T2_6.l.l T3_5.r.r T4_6.l.r T5_3.l.r suffix2213 = some suffix2214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.l.v).add T3_5.r.r.v).add T4_6.l.r.v).add T5_3.l.r.v) T1_0.l.l T2_6.l.l T3_5.r.r T4_6.l.r T5_3.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2214
  | decide +kernel

theorem ok_root_5_6_3_b4_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.r.v).add T3_5.r.l.v).add T4_6.l.l.v).add T5_3.l.l.v) T1_0.l.l T2_6.l.r T3_5.r.l T4_6.l.l T5_3.l.l suffix2214 = some suffix2246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.r.v).add T3_5.r.l.v).add T4_6.l.l.v).add T5_3.l.l.v) T1_0.l.l T2_6.l.r T3_5.r.l T4_6.l.l T5_3.l.l ([0, 3815950634045616134, 3941730808225157126, 3887788716834426886, 4031618409584177158, 3046397876775149574, 3019183086927646726, 3271305518587265030, 3307141093491679238, 3519372224408219654, 3573274948446990342, 1, 3681097843524038662, 2965746061558452230, 2938636717453053958, 1, 4608443378398736990, 4428163298532414414, 4608158068426842494, 4607982395447894646, 171, 195, 4005163825063673862, 4212013220701503494, 4419995365952925806, 4149674049942483486, 21, 4599594925287796774, 3582739166845677574, 3663681115144105990, 3663461393747718150, 3771407330536656902] ++ tail) = some tail from by
      intro tail
      rfl) suffix2246
  | decide +kernel

theorem ok_root_5_6_3_b4_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.r.v).add T3_5.r.l.v).add T4_6.l.l.v).add T5_3.l.r.v) T1_0.l.l T2_6.l.r T3_5.r.l T4_6.l.l T5_3.l.r suffix2246 = some suffix2279 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.r.v).add T3_5.r.l.v).add T4_6.l.l.v).add T5_3.l.r.v) T1_0.l.l T2_6.l.r T3_5.r.l T4_6.l.l T5_3.l.r ([0, 4067401138494574598, 3851052666205327718, 4175382191702953990, 3959165446203208054, 2946879597204115462, 2829461032185245702, 3324918332329279494, 13, 3618144119257223174, 3545937227601146014, 3752988573531795462, 3815845728844550150, 2884479404442341382, 2812290135053963270, 3163412623927619590, 3145257719673573382, 4130881862919775538, 3869646764972623418, 4607789121667883862, 4400579601217873010, 4319954793024172118, 3842502863753425622, 4220778844961431774, 3959508493830480510, 3915407859100644198, 3717188014514213986, 4347349425819283886, 4122143090531316454, 3735571943755829254, 3654331516030070982, 3879318104357097478, 3978195337829707782] ++ tail) = some tail from by
      intro tail
      rfl) suffix2279
  | decide +kernel

theorem ok_root_5_6_3_b4_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.r.v).add T3_5.r.l.v).add T4_6.l.r.v).add T5_3.l.l.v) T1_0.l.l T2_6.l.r T3_5.r.l T4_6.l.r T5_3.l.l suffix2279 = some suffix2280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.r.v).add T3_5.r.l.v).add T4_6.l.r.v).add T5_3.l.l.v) T1_0.l.l T2_6.l.r T3_5.r.l T4_6.l.r T5_3.l.l ([3770915148964765702] ++ tail) = some tail from by
      intro tail
      rfl) suffix2280
  | decide +kernel

theorem ok_root_5_6_3_b4_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.r.v).add T3_5.r.l.v).add T4_6.l.r.v).add T5_3.l.r.v) T1_0.l.l T2_6.l.r T3_5.r.l T4_6.l.r T5_3.l.r suffix2280 = some suffix2281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.r.v).add T3_5.r.l.v).add T4_6.l.r.v).add T5_3.l.r.v) T1_0.l.l T2_6.l.r T3_5.r.l T4_6.l.r T5_3.l.r ([3824712645860405254] ++ tail) = some tail from by
      intro tail
      rfl) suffix2281
  | decide +kernel

theorem ok_root_5_6_3_b4_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.r.v).add T3_5.r.r.v).add T4_6.l.l.v).add T5_3.l.l.v) T1_0.l.l T2_6.l.r T3_5.r.r T4_6.l.l T5_3.l.l suffix2281 = some suffix2303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.r.v).add T3_5.r.r.v).add T4_6.l.l.v).add T5_3.l.l.v) T1_0.l.l T2_6.l.r T3_5.r.r T4_6.l.l T5_3.l.l ([0, 2515351258809425926, 2398143585534541830, 1, 2794152759986167814, 1, 1966123391293784070, 1, 171, 171, 3298591033585393670, 3352449871803318278, 2452626319643803654, 2065453744046034950, 1, 2776402330300473350, 2957029047549349894, 2920930122128248838, 1, 3181778655905587206, 1, 2407757216798760966] ++ tail) = some tail from by
      intro tail
      rfl) suffix2303
  | decide +kernel

theorem ok_root_5_6_3_b4_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.r.v).add T3_5.r.r.v).add T4_6.l.l.v).add T5_3.l.r.v) T1_0.l.l T2_6.l.r T3_5.r.r T4_6.l.l T5_3.l.r suffix2303 = some suffix2334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.r.v).add T3_5.r.r.v).add T4_6.l.l.v).add T5_3.l.r.v) T1_0.l.l T2_6.l.r T3_5.r.r T4_6.l.l T5_3.l.r ([0, 2226857570988711942, 1983478842423918598, 2730944301749460998, 13, 1731848503168557062, 1398476878299840518, 1, 2353371205344555014, 2200161071706411014, 1, 2641197429259403270, 1, 1741066503252320262, 1, 191, 2537008728279310350, 3397231202109980678, 3288942741238817006, 2101143947205312518, 1758712535409975302, 2704195537646600198, 13, 2866790444228071430, 2767597216455823366, 3190671750588047366, 3181524088504844294, 2272605470758600710, 2074394568160108550, 2686558730843627526, 2605397408051978246] ++ tail) = some tail from by
      intro tail
      rfl) suffix2334
  | decide +kernel

theorem ok_root_5_6_3_b4_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.r.v).add T3_5.r.r.v).add T4_6.l.r.v).add T5_3.l.l.v) T1_0.l.l T2_6.l.r T3_5.r.r T4_6.l.r T5_3.l.l suffix2334 = some suffix2335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.r.v).add T3_5.r.r.v).add T4_6.l.r.v).add T5_3.l.l.v) T1_0.l.l T2_6.l.r T3_5.r.r T4_6.l.r T5_3.l.l ([3208730190085947398] ++ tail) = some tail from by
      intro tail
      rfl) suffix2335
  | decide +kernel

theorem ok_root_5_6_3_b4_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.r.v).add T3_5.r.r.v).add T4_6.l.r.v).add T5_3.l.r.v) T1_0.l.l T2_6.l.r T3_5.r.r T4_6.l.r T5_3.l.r suffix2335 = some suffix2336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.l.r.v).add T3_5.r.r.v).add T4_6.l.r.v).add T5_3.l.r.v) T1_0.l.l T2_6.l.r T3_5.r.r T4_6.l.r T5_3.l.r ([3100512295326318598] ++ tail) = some tail from by
      intro tail
      rfl) suffix2336
  | decide +kernel

theorem ok_root_5_6_3_b4_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.l.v).add T3_5.r.l.v).add T4_6.l.l.v).add T5_3.l.l.v) T1_0.l.r T2_6.l.l T3_5.r.l T4_6.l.l T5_3.l.l suffix2336 = some suffix2356 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.l.v).add T3_5.r.l.v).add T4_6.l.l.v).add T5_3.l.l.v) T1_0.l.r T2_6.l.l T3_5.r.l T4_6.l.l T5_3.l.l ([0, 4607322508357516210, 4499104364757908678, 4607287934561909410, 4255998401809849338, 4409279119134070786, 4202095944013429058, 4608016896734759130, 4517804385599588842, 4607656914218338338, 171, 4607850548607346802, 4607920978093614338, 4607701341854500442, 4607762313141968126, 4499517798443130422, 4266033398412938082, 4608417041766189578, 4608219425782467418, 4608008740834208042] ++ tail) = some tail from by
      intro tail
      rfl) suffix2356
  | decide +kernel

theorem ok_root_5_6_3_b4_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.l.v).add T3_5.r.l.v).add T4_6.l.l.v).add T5_3.l.r.v) T1_0.l.r T2_6.l.l T3_5.r.l T4_6.l.l T5_3.l.r suffix2356 = some suffix2374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.l.v).add T3_5.r.l.v).add T4_6.l.l.v).add T5_3.l.r.v) T1_0.l.r T2_6.l.l T3_5.r.l T4_6.l.l T5_3.l.r ([0, 4255910019214531934, 3958734438040567022, 3715487281508138414, 4274592499434850970, 4049403764923026194, 17, 4562489465931737618, 4184160708911737634, 4400465433108645794, 4184239874352908442, 4355270806285066022, 9, 9, 4337941978559917070, 4085705258004868230, 4607833016340838962, 4553631628392405786] ++ tail) = some tail from by
      intro tail
      rfl) suffix2374
  | decide +kernel

theorem ok_root_5_6_3_b4_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.l.v).add T3_5.r.l.v).add T4_6.l.r.v).add T5_3.l.l.v) T1_0.l.r T2_6.l.l T3_5.r.l T4_6.l.r T5_3.l.l suffix2374 = some suffix2375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.l.v).add T3_5.r.l.v).add T4_6.l.r.v).add T5_3.l.l.v) T1_0.l.r T2_6.l.l T3_5.r.l T4_6.l.r T5_3.l.l ([4607850755344721154] ++ tail) = some tail from by
      intro tail
      rfl) suffix2375
  | decide +kernel

theorem ok_root_5_6_3_b4_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.l.v).add T3_5.r.l.v).add T4_6.l.r.v).add T5_3.l.r.v) T1_0.l.r T2_6.l.l T3_5.r.l T4_6.l.r T5_3.l.r suffix2375 = some suffix2376 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.l.v).add T3_5.r.l.v).add T4_6.l.r.v).add T5_3.l.r.v) T1_0.l.r T2_6.l.l T3_5.r.l T4_6.l.r T5_3.l.r ([4193519752298833594] ++ tail) = some tail from by
      intro tail
      rfl) suffix2376
  | decide +kernel

theorem ok_root_5_6_3_b4_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.l.v).add T3_5.r.r.v).add T4_6.l.l.v).add T5_3.l.l.v) T1_0.l.r T2_6.l.l T3_5.r.r T4_6.l.l T5_3.l.l suffix2376 = some suffix2409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.l.v).add T3_5.r.r.v).add T4_6.l.l.v).add T5_3.l.l.v) T1_0.l.r T2_6.l.l T3_5.r.r T4_6.l.l T5_3.l.l ([0, 3527382498600294450, 3306618198735985074, 3851378123887318610, 3662165366777493450, 2784961255746573970, 2613701350214604810, 5, 5, 171, 171, 4284022754817069678, 4004729209049977986, 171, 171, 3600069348649767054, 3370253826082280166, 3752759944764463794, 3554531261051575210, 5, 5, 5, 5, 5, 5, 183, 199, 4608347597341111810, 4608132384922425234, 183, 191, 4212479732471640974, 3924126210874955194] ++ tail) = some tail from by
      intro tail
      rfl) suffix2409
  | decide +kernel

theorem ok_root_5_6_3_b4_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.l.v).add T3_5.r.r.v).add T4_6.l.l.v).add T5_3.l.r.v) T1_0.l.r T2_6.l.l T3_5.r.r T4_6.l.l T5_3.l.r suffix2409 = some suffix2435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.l.v).add T3_5.r.r.v).add T4_6.l.l.v).add T5_3.l.r.v) T1_0.l.r T2_6.l.l T3_5.r.r T4_6.l.l T5_3.l.r ([0, 3135331982267914994, 13, 13, 2460438302596012354, 191, 3270554508413712722, 3779461266633782802, 13, 191, 2370454708646483866, 3171963500931642530, 3432806622143978646, 3342558853614017942, 5, 5, 5, 5, 4455018758720723970, 4103606089231326486, 4355851649458542834, 4139590906322360826, 191, 3036995973948644026, 3707830283324667738, 3509548754283935890] ++ tail) = some tail from by
      intro tail
      rfl) suffix2435
  | decide +kernel

theorem ok_root_5_6_3_b4_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.l.v).add T3_5.r.r.v).add T4_6.l.r.v).add T5_3.l.l.v) T1_0.l.r T2_6.l.l T3_5.r.r T4_6.l.r T5_3.l.l suffix2435 = some suffix2436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.l.v).add T3_5.r.r.v).add T4_6.l.r.v).add T5_3.l.l.v) T1_0.l.r T2_6.l.l T3_5.r.r T4_6.l.r T5_3.l.l ([4311673273416127102] ++ tail) = some tail from by
      intro tail
      rfl) suffix2436
  | decide +kernel

theorem ok_root_5_6_3_b4_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.l.v).add T3_5.r.r.v).add T4_6.l.r.v).add T5_3.l.r.v) T1_0.l.r T2_6.l.l T3_5.r.r T4_6.l.r T5_3.l.r suffix2436 = some suffix2437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.l.v).add T3_5.r.r.v).add T4_6.l.r.v).add T5_3.l.r.v) T1_0.l.r T2_6.l.l T3_5.r.r T4_6.l.r T5_3.l.r ([3690062175118480658] ++ tail) = some tail from by
      intro tail
      rfl) suffix2437
  | decide +kernel

theorem ok_root_5_6_3_b4_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.r.v).add T3_5.r.l.v).add T4_6.l.l.v).add T5_3.l.l.v) T1_0.l.r T2_6.l.r T3_5.r.l T4_6.l.l T5_3.l.l suffix2437 = some suffix2460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.r.v).add T3_5.r.l.v).add T4_6.l.l.v).add T5_3.l.l.v) T1_0.l.r T2_6.l.r T3_5.r.l T4_6.l.l T5_3.l.l ([0, 4392534100975281778, 4185307117263603554, 4554211474748663266, 175, 195, 4608540612623737430, 4608364956816229246, 21, 3996648170526389682, 21, 4456437381775036702, 4159041734391911150, 21, 4608953856602206454, 9, 4455918627033728858, 4230633298707204194, 4608540500350133962, 21, 21, 4005910319039506034, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2460
  | decide +kernel

theorem ok_root_5_6_3_b4_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.r.v).add T3_5.r.l.v).add T4_6.l.l.v).add T5_3.l.r.v) T1_0.l.r T2_6.l.r T3_5.r.l T4_6.l.l T5_3.l.r suffix2460 = some suffix2491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.r.v).add T3_5.r.l.v).add T4_6.l.l.v).add T5_3.l.r.v) T1_0.l.r T2_6.l.r T3_5.r.l T4_6.l.l T5_3.l.r ([0, 3996103285204846610, 9, 4365033953659561666, 4175873998986757994, 4149261230569580138, 3869967762237818746, 4608167302161138818, 4409912238733944234, 3843455551890458210, 9, 4131396129418700090, 9, 3915715602096944202, 3690438992554091858, 4347657211765211798, 4113399705347351510, 9, 9, 9, 4023388697039776026, 9, 4392315010397628346, 9, 9, 9, 9, 9, 9, 4140631958372189690, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2491
  | decide +kernel

theorem ok_root_5_6_3_b4_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.r.v).add T3_5.r.l.v).add T4_6.l.r.v).add T5_3.l.l.v) T1_0.l.r T2_6.l.r T3_5.r.l T4_6.l.r T5_3.l.l suffix2491 = some suffix2492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.r.v).add T3_5.r.l.v).add T4_6.l.r.v).add T5_3.l.l.v) T1_0.l.r T2_6.l.r T3_5.r.l T4_6.l.r T5_3.l.l ([4608787272067260758] ++ tail) = some tail from by
      intro tail
      rfl) suffix2492
  | decide +kernel

theorem ok_root_5_6_3_b4_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.r.v).add T3_5.r.l.v).add T4_6.l.r.v).add T5_3.l.r.v) T1_0.l.r T2_6.l.r T3_5.r.l T4_6.l.r T5_3.l.r suffix2492 = some suffix2493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.r.v).add T3_5.r.l.v).add T4_6.l.r.v).add T5_3.l.r.v) T1_0.l.r T2_6.l.r T3_5.r.l T4_6.l.r T5_3.l.r ([3942315996712903662] ++ tail) = some tail from by
      intro tail
      rfl) suffix2493
  | decide +kernel

theorem ok_root_5_6_3_b4_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.r.v).add T3_5.r.r.v).add T4_6.l.l.v).add T5_3.l.l.v) T1_0.l.r T2_6.l.r T3_5.r.r T4_6.l.l T5_3.l.l suffix2493 = some suffix2526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.r.v).add T3_5.r.r.v).add T4_6.l.l.v).add T5_3.l.l.v) T1_0.l.r T2_6.l.r T3_5.r.r T4_6.l.l T5_3.l.l ([0, 171, 171, 4149613342025162758, 4464549274694082566, 171, 171, 3325929350970048518, 3415834672890503174, 3637178049154404358, 3763191229571059718, 3735800428427485190, 3879792805910650886, 2930350411639136262, 191, 1, 3200065750562144262, 175, 199, 4608953968983016238, 4608760746750805130, 211, 191, 4312174074749321222, 4510095539048444150, 4565024926795411870, 4222505399517750190, 21, 4609323198103175654, 3691731263584657414, 3880900451946283014, 3799193845152186374, 4006263070075863046] ++ tail) = some tail from by
      intro tail
      rfl) suffix2526
  | decide +kernel

theorem ok_root_5_6_3_b4_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.r.v).add T3_5.r.r.v).add T4_6.l.l.v).add T5_3.l.r.v) T1_0.l.r T2_6.l.r T3_5.r.r T4_6.l.l T5_3.l.r suffix2526 = some suffix2559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.r.v).add T3_5.r.r.v).add T4_6.l.l.v).add T5_3.l.r.v) T1_0.l.r T2_6.l.r T3_5.r.r T4_6.l.l T5_3.l.r ([0, 191, 199, 4212198256326517262, 3932860730111214542, 191, 191, 3460642477375406150, 3217289767655252542, 195, 2904094505734213986, 4032739653255421958, 4203657000123203590, 191, 207, 3217983688208154630, 3226859298003255302, 199, 199, 4608558719810561482, 4491289370637510402, 191, 199, 4149622850787865470, 3861225348738766146, 199, 3690729186313946714, 4411024231536927598, 4149701155479692482, 199, 199, 4249326014898995206, 4429259442946621542] ++ tail) = some tail from by
      intro tail
      rfl) suffix2559
  | decide +kernel

theorem ok_root_5_6_3_b4_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.r.v).add T3_5.r.r.v).add T4_6.l.r.v).add T5_3.l.l.v) T1_0.l.r T2_6.l.r T3_5.r.r T4_6.l.r T5_3.l.l suffix2559 = some suffix2560 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.r.v).add T3_5.r.r.v).add T4_6.l.r.v).add T5_3.l.l.v) T1_0.l.r T2_6.l.r T3_5.r.r T4_6.l.r T5_3.l.l ([3979118730979033094] ++ tail) = some tail from by
      intro tail
      rfl) suffix2560
  | decide +kernel

theorem ok_root_5_6_3_b4_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.r.v).add T3_5.r.r.v).add T4_6.l.r.v).add T5_3.l.r.v) T1_0.l.r T2_6.l.r T3_5.r.r T4_6.l.r T5_3.l.r suffix2560 = some suffix2561 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.l.r.v).add T3_5.r.r.v).add T4_6.l.r.v).add T5_3.l.r.v) T1_0.l.r T2_6.l.r T3_5.r.r T4_6.l.r T5_3.l.r ([3969980242388205686] ++ tail) = some tail from by
      intro tail
      rfl) suffix2561
  | decide +kernel

theorem ok_root_5_6_3_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_5.r.v).add T4_6.l.v).add T5_3.l.v) T1_0.l T2_6.l T3_5.r T4_6.l T5_3.l suffix2118 = some suffix2561 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_0.l T2_6.l T3_5.r T4_6.l T5_3.l suffix2119 = some suffix2561
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2336)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2214)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2168)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2166)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2147)
            · exact ok_root_5_6_3_b4_b0
            · exact ok_root_5_6_3_b4_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2167)
            · exact ok_root_5_6_3_b4_b2
            · exact ok_root_5_6_3_b4_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2212)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2198)
            · exact ok_root_5_6_3_b4_b4
            · exact ok_root_5_6_3_b4_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2213)
            · exact ok_root_5_6_3_b4_b6
            · exact ok_root_5_6_3_b4_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2281)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2279)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2246)
            · exact ok_root_5_6_3_b4_b8
            · exact ok_root_5_6_3_b4_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2280)
            · exact ok_root_5_6_3_b4_b10
            · exact ok_root_5_6_3_b4_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2334)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2303)
            · exact ok_root_5_6_3_b4_b12
            · exact ok_root_5_6_3_b4_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2335)
            · exact ok_root_5_6_3_b4_b14
            · exact ok_root_5_6_3_b4_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2437)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2376)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2374)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2356)
            · exact ok_root_5_6_3_b4_b16
            · exact ok_root_5_6_3_b4_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2375)
            · exact ok_root_5_6_3_b4_b18
            · exact ok_root_5_6_3_b4_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2435)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2409)
            · exact ok_root_5_6_3_b4_b20
            · exact ok_root_5_6_3_b4_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2436)
            · exact ok_root_5_6_3_b4_b22
            · exact ok_root_5_6_3_b4_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2493)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2491)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2460)
            · exact ok_root_5_6_3_b4_b24
            · exact ok_root_5_6_3_b4_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2492)
            · exact ok_root_5_6_3_b4_b26
            · exact ok_root_5_6_3_b4_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2559)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2526)
            · exact ok_root_5_6_3_b4_b28
            · exact ok_root_5_6_3_b4_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2560)
            · exact ok_root_5_6_3_b4_b30
            · exact ok_root_5_6_3_b4_b31

theorem ok_root_5_6_3_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_5.r.v).add T4_6.l.v).add T5_3.r.v) T1_0.l T2_6.l T3_5.r T4_6.l T5_3.r suffix2561 = some suffix2625 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_5.r.v).add T4_6.l.v).add T5_3.r.v) T1_0.l T2_6.l T3_5.r T4_6.l T5_3.r ([0, 2540478786930870202, 0, 2919875856257536990, 2613701373030995298, 3545471996625572262, 0, 13, 1992898967888146438, 13, 1470797946561892358, 2415402742826386118, 13, 13, 2614325664546418694, 2379962973926977574, 3145328474687827974, 1804099713275916294, 13, 13, 1605405720075154286, 2920184107145977862, 3144721491600517634, 0, 13, 13, 3779250158928657878, 13, 2856588380681026606, 3136514204235417338, 9, 3519021483356251490, 0, 3370025125144651394, 3009640354915182530, 13, 203, 13, 13, 3307818227512538014, 3037470342834705642, 3987334778757955966, 3672012350198522638, 1048050082028848286, 2137296668699635878, 3190663787198308358, 13, 3608996529900906938, 9, 4175993347537127434, 13, 1605977466178222378, 2856975407538096642, 3617890231229941402, 9, 9, 9, 9, 1723945962191079146, 9, 4023741910855287462, 3663313091508266066, 2425297839407629962, 3492422759666148022] ++ tail) = some tail from by
      intro tail
      rfl) suffix2625
  | decide +kernel

theorem ok_root_5_6_3_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_5.r.v).add T4_6.r.v).add T5_3.l.v) T1_0.l T2_6.l T3_5.r T4_6.r T5_3.l suffix2625 = some suffix2626 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_5.r.v).add T4_6.r.v).add T5_3.l.v) T1_0.l T2_6.l T3_5.r T4_6.r T5_3.l ([3951050964980752390] ++ tail) = some tail from by
      intro tail
      rfl) suffix2626
  | decide +kernel

theorem ok_root_5_6_3_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_5.r.v).add T4_6.r.v).add T5_3.r.v) T1_0.l T2_6.l T3_5.r T4_6.r T5_3.r suffix2626 = some suffix2627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_5.r.v).add T4_6.r.v).add T5_3.r.v) T1_0.l T2_6.l T3_5.r T4_6.r T5_3.r ([3343372963329950382] ++ tail) = some tail from by
      intro tail
      rfl) suffix2627
  | decide +kernel

theorem ok_root_5_6_3_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_5.l.v).add T4_6.l.v).add T5_3.l.v) T1_0.l T2_6.r T3_5.l T4_6.l T5_3.l suffix2627 = some suffix2632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_5.l.v).add T4_6.l.v).add T5_3.l.v) T1_0.l T2_6.r T3_5.l T4_6.l T5_3.l ([0, 3798340571169206846, 3442617988006073342, 3699068505270284934, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2632
  | decide +kernel

theorem ok_root_5_6_3_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_5.l.v).add T4_6.l.v).add T5_3.r.v) T1_0.l T2_6.r T3_5.l T4_6.l T5_3.r suffix2632 = some suffix2633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_5.l.v).add T4_6.l.v).add T5_3.r.v) T1_0.l T2_6.r T3_5.l T4_6.l T5_3.r ([3064562073119712818] ++ tail) = some tail from by
      intro tail
      rfl) suffix2633
  | decide +kernel

theorem ok_root_5_6_3_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_5.l.v).add T4_6.r.v).add T5_3.l.v) T1_0.l T2_6.r T3_5.l T4_6.r T5_3.l suffix2633 = some suffix2633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_5.l.v).add T4_6.r.v).add T5_3.l.v) T1_0.l T2_6.r T3_5.l T4_6.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2633
  | decide +kernel

theorem ok_root_5_6_3_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_5.l.v).add T4_6.r.v).add T5_3.r.v) T1_0.l T2_6.r T3_5.l T4_6.r T5_3.r suffix2633 = some suffix2634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_5.l.v).add T4_6.r.v).add T5_3.r.v) T1_0.l T2_6.r T3_5.l T4_6.r T5_3.r ([3163439070746645858] ++ tail) = some tail from by
      intro tail
      rfl) suffix2634
  | decide +kernel

theorem ok_root_5_6_3_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_5.r.v).add T4_6.l.v).add T5_3.l.v) T1_0.l T2_6.r T3_5.r T4_6.l T5_3.l suffix2634 = some suffix2655 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_5.r.v).add T4_6.l.v).add T5_3.l.v) T1_0.l T2_6.r T3_5.r T4_6.l T5_3.l ([0, 3443136700626808838, 3407011717027049478, 3492395208378806278, 3528336434735198214, 2903118085272526854, 2731946535506022406, 1, 5, 1, 3853210436232221334, 3416194421487588466, 4159148073487003742, 3690676963807036118, 3583601424215007238, 3475489266802327646, 3592134081412276230, 3628119356886106118, 3407415766032806766, 3407987641096114182, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2655
  | decide +kernel

theorem ok_root_5_6_3_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_5.r.v).add T4_6.l.v).add T5_3.r.v) T1_0.l T2_6.r T3_5.r T4_6.l T5_3.r suffix2655 = some suffix2684 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_5.r.v).add T4_6.l.v).add T5_3.r.v) T1_0.l T2_6.r T3_5.r T4_6.l T5_3.r ([0, 3073666274211500630, 2857449545992164302, 3501227193331667062, 3253546694343021134, 2488717447431409670, 2182438037483278358, 2938734388628738054, 2830577989118676998, 5, 3465629104239874054, 2714064129432686598, 1, 3172894617342256506, 9, 3415904592799384634, 9, 3002268344199873294, 2713835683678471322, 3474874090046464262, 3154968854072812278, 9, 9, 9, 9, 3128518405354910190, 9, 3452593268593922126, 3209231719998755366] ++ tail) = some tail from by
      intro tail
      rfl) suffix2684
  | decide +kernel

theorem ok_root_5_6_3_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_5.r.v).add T4_6.r.v).add T5_3.l.v) T1_0.l T2_6.r T3_5.r T4_6.r T5_3.l suffix2684 = some suffix2685 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_5.r.v).add T4_6.r.v).add T5_3.l.v) T1_0.l T2_6.r T3_5.r T4_6.r T5_3.l ([3317274303026479110] ++ tail) = some tail from by
      intro tail
      rfl) suffix2685
  | decide +kernel

theorem ok_root_5_6_3_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_5.r.v).add T4_6.r.v).add T5_3.r.v) T1_0.l T2_6.r T3_5.r T4_6.r T5_3.r suffix2685 = some suffix2686 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_5.r.v).add T4_6.r.v).add T5_3.r.v) T1_0.l T2_6.r T3_5.r T4_6.r T5_3.r ([3119107268720697830] ++ tail) = some tail from by
      intro tail
      rfl) suffix2686
  | decide +kernel

theorem ok_root_5_6_3_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_5.l.v).add T4_6.l.v).add T5_3.l.v) T1_0.r T2_6.l T3_5.l T4_6.l T5_3.l suffix2686 = some suffix2687 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_5.l.v).add T4_6.l.v).add T5_3.l.v) T1_0.r T2_6.l T3_5.l T4_6.l T5_3.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2687
  | decide +kernel

theorem ok_root_5_6_3_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_5.l.v).add T4_6.l.v).add T5_3.r.v) T1_0.r T2_6.l T3_5.l T4_6.l T5_3.r suffix2687 = some suffix2688 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_5.l.v).add T4_6.l.v).add T5_3.r.v) T1_0.r T2_6.l T3_5.l T4_6.l T5_3.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2688
  | decide +kernel


end MUB6Joint.Seed0Native.Slab00_06
