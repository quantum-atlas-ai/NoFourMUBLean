import MUB6Joint.FirstArithmetic.Parts.Slab08_04.Part001

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab08_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_2_9_2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_2.l.v).add T4_9.r.v).add T5_2.r.v) T1_8.r T2_4.l T3_2.l T4_9.r T5_2.r suffix1094 = some suffix1889 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_8.r T2_4.l T3_2.l T4_9.r T5_2.r suffix1095 = some suffix1889
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1505)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1336)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1227)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1161)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1128)
            · exact ok_root_2_9_2_b19_b0
            · exact ok_root_2_9_2_b19_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1194)
            · exact ok_root_2_9_2_b19_b2
            · exact ok_root_2_9_2_b19_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1270)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1250)
            · exact ok_root_2_9_2_b19_b4
            · exact ok_root_2_9_2_b19_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1303)
            · exact ok_root_2_9_2_b19_b6
            · exact ok_root_2_9_2_b19_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1444)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1378)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1359)
            · exact ok_root_2_9_2_b19_b8
            · exact ok_root_2_9_2_b19_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1411)
            · exact ok_root_2_9_2_b19_b10
            · exact ok_root_2_9_2_b19_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1446)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1445)
            · exact ok_root_2_9_2_b19_b12
            · exact ok_root_2_9_2_b19_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1478)
            · exact ok_root_2_9_2_b19_b14
            · exact ok_root_2_9_2_b19_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1702)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1629)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1563)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1531)
            · exact ok_root_2_9_2_b19_b16
            · exact ok_root_2_9_2_b19_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1596)
            · exact ok_root_2_9_2_b19_b18
            · exact ok_root_2_9_2_b19_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1647)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1636)
            · exact ok_root_2_9_2_b19_b20
            · exact ok_root_2_9_2_b19_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1675)
            · exact ok_root_2_9_2_b19_b22
            · exact ok_root_2_9_2_b19_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1821)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1755)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1728)
            · exact ok_root_2_9_2_b19_b24
            · exact ok_root_2_9_2_b19_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1788)
            · exact ok_root_2_9_2_b19_b26
            · exact ok_root_2_9_2_b19_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1823)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1822)
            · exact ok_root_2_9_2_b19_b28
            · exact ok_root_2_9_2_b19_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1856)
            · exact ok_root_2_9_2_b19_b30
            · exact ok_root_2_9_2_b19_b31

theorem ok_root_2_9_2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_2.r.v).add T4_9.l.v).add T5_2.l.v) T1_8.r T2_4.l T3_2.r T4_9.l T5_2.l suffix1889 = some suffix1889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_2.r.v).add T4_9.l.v).add T5_2.l.v) T1_8.r T2_4.l T3_2.r T4_9.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1889
  | decide +kernel

theorem ok_root_2_9_2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_2.r.v).add T4_9.l.v).add T5_2.r.v) T1_8.r T2_4.l T3_2.r T4_9.l T5_2.r suffix1889 = some suffix1890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_2.r.v).add T4_9.l.v).add T5_2.r.v) T1_8.r T2_4.l T3_2.r T4_9.l T5_2.r ([3129121082506743998] ++ tail) = some tail from by
      intro tail
      rfl) suffix1890
  | decide +kernel

theorem ok_root_2_9_2_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_2.r.v).add T4_9.r.v).add T5_2.l.v) T1_8.r T2_4.l T3_2.r T4_9.r T5_2.l suffix1890 = some suffix1891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_2.r.v).add T4_9.r.v).add T5_2.l.v) T1_8.r T2_4.l T3_2.r T4_9.r T5_2.l ([4511105169794013266] ++ tail) = some tail from by
      intro tail
      rfl) suffix1891
  | decide +kernel

theorem ok_root_2_9_2_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_2.r.v).add T4_9.r.v).add T5_2.r.v) T1_8.r T2_4.l T3_2.r T4_9.r T5_2.r suffix1891 = some suffix1904 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_2.r.v).add T4_9.r.v).add T5_2.r.v) T1_8.r T2_4.l T3_2.r T4_9.r T5_2.r ([0, 3138725998695027462, 3425809579413344262, 3864087157539517538, 3717611210525688710, 4610395587959128598, 4608307765300617462, 3619802788420130674, 3441898001606379090, 3907324458473362230, 4400905239240351878, 4609279128553477378, 4508111882160636962] ++ tail) = some tail from by
      intro tail
      rfl) suffix1904
  | decide +kernel

theorem ok_root_2_9_2_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_2.l.v).add T4_9.l.v).add T5_2.l.v) T1_8.r T2_4.r T3_2.l T4_9.l T5_2.l suffix1904 = some suffix1904 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_2.l.v).add T4_9.l.v).add T5_2.l.v) T1_8.r T2_4.r T3_2.l T4_9.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1904
  | decide +kernel

theorem ok_root_2_9_2_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_2.l.v).add T4_9.l.v).add T5_2.r.v) T1_8.r T2_4.r T3_2.l T4_9.l T5_2.r suffix1904 = some suffix1905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_2.l.v).add T4_9.l.v).add T5_2.r.v) T1_8.r T2_4.r T3_2.l T4_9.l T5_2.r ([3416185328452448262] ++ tail) = some tail from by
      intro tail
      rfl) suffix1905
  | decide +kernel

theorem ok_root_2_9_2_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_2.l.v).add T4_9.r.v).add T5_2.l.v) T1_8.r T2_4.r T3_2.l T4_9.r T5_2.l suffix1905 = some suffix1911 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_2.l.v).add T4_9.r.v).add T5_2.l.v) T1_8.r T2_4.r T3_2.l T4_9.r T5_2.l ([0, 3363027844792305370, 21, 3673662566573282858, 3763373222893877354, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1911
  | decide +kernel

theorem ok_root_2_9_2_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_2.l.v).add T4_9.r.v).add T5_2.r.v) T1_8.r T2_4.r T3_2.l T4_9.r T5_2.r suffix1911 = some suffix2012 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_2.l.v).add T4_9.r.v).add T5_2.r.v) T1_8.r T2_4.r T3_2.l T4_9.r T5_2.r ([0, 4294833825559740422, 4013751987683614726, 4330184660993942534, 4318958496217649862, 4609444271313896006, 4607453519051575638, 4563546586156225286, 3886613860171629454, 0, 3808761063333225658, 4608915738380206710, 3529256410889733754, 4608457894347187322, 21, 4608863670114116038, 21, 4608432373236130702, 21, 4078721954679993602, 4608155477662589830, 3673081328113714970, 4607530542213596602, 21, 4608235282055570102, 4312636455824467330, 4607672082420253842, 17, 21, 21, 0, 4562152773603074646, 17, 4039735164634608914, 17, 4607259619371975086, 3787534684736422910, 4156829201396257858, 3526325828720948618, 4445059285666419566, 17, 17, 17, 17, 4075764863780520918, 17, 3697462391524427210, 17, 17, 17, 17, 17, 4608917683554529766, 4445060750576230758, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 4607822225542906806, 21, 21, 21, 21, 21, 21, 21, 21, 0, 4607383125216543030, 1, 4291937559374779262, 3625405209384195346, 21, 21, 3733491763549164690, 21, 1, 21, 4237894750854120190, 3616398182221407410, 3850585053573498122, 3404728930747278842, 21, 3742499113437791266, 4012714897705829450, 3508311855220106626, 21, 21, 17, 21, 21, 21, 4129807981479740618] ++ tail) = some tail from by
      intro tail
      rfl) suffix2012
  | decide +kernel

theorem ok_root_2_9_2_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_2.r.v).add T4_9.l.v).add T5_2.l.v) T1_8.r T2_4.r T3_2.r T4_9.l T5_2.l suffix2012 = some suffix2012 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_2.r.v).add T4_9.l.v).add T5_2.l.v) T1_8.r T2_4.r T3_2.r T4_9.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2012
  | decide +kernel

theorem ok_root_2_9_2_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_2.r.v).add T4_9.l.v).add T5_2.r.v) T1_8.r T2_4.r T3_2.r T4_9.l T5_2.r suffix2012 = some suffix2012 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_2.r.v).add T4_9.l.v).add T5_2.r.v) T1_8.r T2_4.r T3_2.r T4_9.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2012
  | decide +kernel

theorem ok_root_2_9_2_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_2.r.v).add T4_9.r.v).add T5_2.l.v) T1_8.r T2_4.r T3_2.r T4_9.r T5_2.l suffix2012 = some suffix2014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_2.r.v).add T4_9.r.v).add T5_2.l.v) T1_8.r T2_4.r T3_2.r T4_9.r T5_2.l ([0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2014
  | decide +kernel

theorem ok_root_2_9_2_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_2.r.v).add T4_9.r.v).add T5_2.r.v) T1_8.r T2_4.r T3_2.r T4_9.r T5_2.r suffix2014 = some suffix2019 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_2.r.v).add T4_9.r.v).add T5_2.r.v) T1_8.r T2_4.r T3_2.r T4_9.r T5_2.r ([0, 21, 1, 21, 4526125559757505438] ++ tail) = some tail from by
      intro tail
      rfl) suffix2019
  | decide +kernel

theorem ok_root_2_9_2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_8.v).add T2_4.v).add T3_2.v).add T4_9.v).add T5_2.v) T1_8 T2_4 T3_2 T4_9 T5_2 suffix832 = some suffix2019 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_8 T2_4 T3_2 T4_9 T5_2 suffix833 = some suffix2019
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1040)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1039)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1037)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix839)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix834)
            · exact ok_root_2_9_2_b0
            · exact ok_root_2_9_2_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix852)
            · exact ok_root_2_9_2_b2
            · exact ok_root_2_9_2_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1037)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1037)
            · exact ok_root_2_9_2_b4
            · exact ok_root_2_9_2_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1038)
            · exact ok_root_2_9_2_b6
            · exact ok_root_2_9_2_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1040)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1039)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1039)
            · exact ok_root_2_9_2_b8
            · exact ok_root_2_9_2_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1039)
            · exact ok_root_2_9_2_b10
            · exact ok_root_2_9_2_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1040)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1040)
            · exact ok_root_2_9_2_b12
            · exact ok_root_2_9_2_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1040)
            · exact ok_root_2_9_2_b14
            · exact ok_root_2_9_2_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1904)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1889)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1052)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1041)
            · exact ok_root_2_9_2_b16
            · exact ok_root_2_9_2_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1094)
            · exact ok_root_2_9_2_b18
            · exact ok_root_2_9_2_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1890)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1889)
            · exact ok_root_2_9_2_b20
            · exact ok_root_2_9_2_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1891)
            · exact ok_root_2_9_2_b22
            · exact ok_root_2_9_2_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2012)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1905)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1904)
            · exact ok_root_2_9_2_b24
            · exact ok_root_2_9_2_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1911)
            · exact ok_root_2_9_2_b26
            · exact ok_root_2_9_2_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2012)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2012)
            · exact ok_root_2_9_2_b28
            · exact ok_root_2_9_2_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2014)
            · exact ok_root_2_9_2_b30
            · exact ok_root_2_9_2_b31

theorem ok_root_2_9_3 : run_root_2_9 T5_3 suffix2019 = some suffix2232 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_3 ([0, 1, 0, 2678482928601190406, 2033866359375278086, 0, 3036977285832896886, 5, 1, 3126297559623005466, 2441636548660163594, 2495257823663879346, 2360448206019491698, 3008703614412624630, 1, 2756483918872966794, 3450046569074651582, 5, 1, 3359719678107710690, 2423710343202075198, 3396985047197085702, 3499928959536066566, 2885324018232745990, 2082795486680236038, 0, 0, 2020158654142464006, 1937603368519066398, 2144311554130301970, 1, 2531972965938758382, 1, 3206888053028352006, 1, 1659132258572337926, 1658089920518579738, 21, 13, 2189470695873422690, 13, 2856311116443598854, 2693161267953116022, 2639117977566524522, 1, 3053475729249305342, 1, 2027341109624312334, 0, 200708629769220422, 2125707782387422874, 1954605819781707986, 2134714672178092114, 2468174902431593922, 2531031774528148994, 2395923570581395426, 2458973905411069874, 1281123008227831838, 2783232821592438082, 2675146086682507026, 5, 3170542483993539618, 1, 2927347863257781882, 2855290337981191850, 1648431809634367562, 21, 1702369193975519674, 21, 2143880545098250082, 2269822961965233994, 2107693246229035218, 2242801140661500018, 348206006871781490, 2513016886991910570, 2386915865296115746, 2422944748189218794, 2783232959106504170, 2747204127643997754, 2639117581754488706, 2639117598942730106, 2197765325292565786, 2793494005863178478, 2972613244968457338, 2801247726551553194, 3224814327776202758, 0, 3449765004289020798, 3152527308237739490, 1, 3305649905887417714, 5, 1, 3035433988902884714, 2927347735108834762, 2846282701163894538, 5, 3206570937809065210, 1, 3008412442242168466, 2927347734798505658, 3395721680104182946, 3170541629731100210, 1, 3278628183879259602, 1, 2855290287192183986, 1, 3499305085135287270, 1, 0, 1541590067256624538, 1531822005176256442, 13, 13, 2531612327331955454, 2377909259610105290, 2413937953264907794, 2873903490912977574, 2711175717741905186, 13, 13, 2224786846476003106, 2278829930109085466, 13, 1909702161620563210, 0, 1504316621717625154, 21, 21, 21, 1936697370191370346, 13, 1909534914340288890, 21, 2269822541683070898, 2332872927742211986, 2188757593478191314, 2269822412498737282, 2540038613671933714, 2558052943369778978, 2431952067727988794, 2476988046805080082, 21, 21, 13, 1774426960021354986, 2134714595861801066, 21, 2053649673460275530, 21, 2377909044333430746, 13, 2287836931283867842, 2350887283092281474, 2116700248850315042, 2576586750116054154, 2693161146804877066, 2594081826246203058, 2891319110718375098, 2711175254196106378, 0, 2783232512865941146, 2729189394496001722, 2630110039367735242, 2621102934526793650, 2954369418839242274, 2891319049700128354, 2801246936767870802, 2765218191238215514, 3125505822704080346, 17, 2954368976491329290, 17, 3251606736715437434, 1, 3071462682666391202, 2990397983779141330, 2612095804351907690, 17, 2485994937241409618, 17, 2783232675982264050, 2756211078100719370, 2648124609625413602, 2648124626755008466, 17, 17, 17, 17, 3071462803168495178, 17, 2918340364097099578, 17, 2702167762539746962, 3323664932350313382, 3170542132183098978, 2972383800101787202, 1972690983644246726, 0, 3472882239135765470, 3994701447373877878, 3526326725739734418, 0, 3431750374161364082, 1, 3314657046177784978, 3170541647279597202, 2999405088963843658, 1, 3395721817408570874, 1, 3976686723256017422] ++ tail) = some tail from by
      intro tail
      rfl) suffix2232
  | decide +kernel

theorem ok_root_2_9_4 : run_root_2_9 T5_4 suffix2232 = some suffix2233 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_4 ([2181610442671034374] ++ tail) = some tail from by
      intro tail
      rfl) suffix2233
  | decide +kernel

theorem ok_root_2_9_5 : run_root_2_9 T5_5 suffix2233 = some suffix2233 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2233
  | decide +kernel

theorem ok_root_2_9_6 : run_root_2_9 T5_6 suffix2233 = some suffix2233 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2233
  | decide +kernel

theorem ok_root_2_9_7 : run_root_2_9 T5_7 suffix2233 = some suffix2233 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2233
  | decide +kernel

theorem ok_root_2_9_8 : run_root_2_9 T5_8 suffix2233 = some suffix2233 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2233
  | decide +kernel

theorem ok_root_2_9_9 : run_root_2_9 T5_9 suffix2233 = some suffix2233 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2233
  | decide +kernel

theorem ok_root_2_9_10 : run_root_2_9 T5_10 suffix2233 = some suffix2233 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2233
  | decide +kernel

theorem ok_root_2_9_11 : run_root_2_9 T5_11 suffix2233 = some suffix2233 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2233
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix829 = some suffix2233 := by
  have h12 : allH [] run_root_2_9 suffix2233 = some suffix2233 := rfl
  have h11 := prepend (f := run_root_2_9) ok_root_2_9_11 h12
  have h10 := prepend (f := run_root_2_9) ok_root_2_9_10 h11
  have h9 := prepend (f := run_root_2_9) ok_root_2_9_9 h10
  have h8 := prepend (f := run_root_2_9) ok_root_2_9_8 h9
  have h7 := prepend (f := run_root_2_9) ok_root_2_9_7 h8
  have h6 := prepend (f := run_root_2_9) ok_root_2_9_6 h7
  have h5 := prepend (f := run_root_2_9) ok_root_2_9_5 h6
  have h4 := prepend (f := run_root_2_9) ok_root_2_9_4 h5
  have h3 := prepend (f := run_root_2_9) ok_root_2_9_3 h4
  have h2 := prepend (f := run_root_2_9) ok_root_2_9_2 h3
  have h1 := prepend (f := run_root_2_9) ok_root_2_9_1 h2
  have h0 := prepend (f := run_root_2_9) ok_root_2_9_0 h1
  exact h0

noncomputable def run_root_2_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_8.v).add T2_4.v).add T3_2.v).add T4_10.v).add v.v) T1_8 T2_4 T3_2 T4_10 v

theorem ok_root_2_10_0 : run_root_2_10 T5_0 suffix2233 = some suffix2233 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2233
  | decide +kernel

theorem ok_root_2_10_1 : run_root_2_10 T5_1 suffix2233 = some suffix2234 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2234
  | decide +kernel

theorem ok_root_2_10_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_2.l.v).add T4_10.l.v).add T5_2.l.v) T1_8.l T2_4.l T3_2.l T4_10.l T5_2.l suffix2235 = some suffix2239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_2.l.v).add T4_10.l.v).add T5_2.l.v) T1_8.l T2_4.l T3_2.l T4_10.l T5_2.l ([0, 2454360647872235930, 2940846833781311690, 3485632185587754850] ++ tail) = some tail from by
      intro tail
      rfl) suffix2239
  | decide +kernel

theorem ok_root_2_10_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_2.l.v).add T4_10.l.v).add T5_2.r.v) T1_8.l T2_4.l T3_2.l T4_10.l T5_2.r suffix2239 = some suffix2257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_2.l.v).add T4_10.l.v).add T5_2.r.v) T1_8.l T2_4.l T3_2.l T4_10.l T5_2.r ([0, 2553536742366381970, 2679637754428962250, 2976875862410380938, 3120358465708586258, 2391407043826780466, 2462256277804242890, 2553158363193162530, 2506852598275488282, 3075796934471468994, 3029156879582508730, 9, 9, 3056954592629270394, 3582455986687833434, 4359295327773152466, 4194832409834640294, 3547821146041874602] ++ tail) = some tail from by
      intro tail
      rfl) suffix2257
  | decide +kernel

theorem ok_root_2_10_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_2.l.v).add T4_10.r.v).add T5_2.l.v) T1_8.l T2_4.l T3_2.l T4_10.r T5_2.l suffix2257 = some suffix2257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_2.l.v).add T4_10.r.v).add T5_2.l.v) T1_8.l T2_4.l T3_2.l T4_10.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2257
  | decide +kernel

theorem ok_root_2_10_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_2.l.v).add T4_10.r.v).add T5_2.r.v) T1_8.l T2_4.l T3_2.l T4_10.r T5_2.r suffix2257 = some suffix2258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_2.l.v).add T4_10.r.v).add T5_2.r.v) T1_8.l T2_4.l T3_2.l T4_10.r T5_2.r ([2759806050087463354] ++ tail) = some tail from by
      intro tail
      rfl) suffix2258
  | decide +kernel

theorem ok_root_2_10_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_2.r.v).add T4_10.l.v).add T5_2.l.v) T1_8.l T2_4.l T3_2.r T4_10.l T5_2.l suffix2258 = some suffix2259 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_2.r.v).add T4_10.l.v).add T5_2.l.v) T1_8.l T2_4.l T3_2.r T4_10.l T5_2.l ([3435250091867351090] ++ tail) = some tail from by
      intro tail
      rfl) suffix2259
  | decide +kernel

theorem ok_root_2_10_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_2.r.v).add T4_10.l.v).add T5_2.r.v) T1_8.l T2_4.l T3_2.r T4_10.l T5_2.r suffix2259 = some suffix2264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_2.r.v).add T4_10.l.v).add T5_2.r.v) T1_8.l T2_4.l T3_2.r T4_10.l T5_2.r ([0, 9, 9, 4016398895464105130, 3942930542109012974] ++ tail) = some tail from by
      intro tail
      rfl) suffix2264
  | decide +kernel

theorem ok_root_2_10_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_2.r.v).add T4_10.r.v).add T5_2.l.v) T1_8.l T2_4.l T3_2.r T4_10.r T5_2.l suffix2264 = some suffix2265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_2.r.v).add T4_10.r.v).add T5_2.l.v) T1_8.l T2_4.l T3_2.r T4_10.r T5_2.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2265
  | decide +kernel

theorem ok_root_2_10_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_2.r.v).add T4_10.r.v).add T5_2.r.v) T1_8.l T2_4.l T3_2.r T4_10.r T5_2.r suffix2265 = some suffix2266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_2.r.v).add T4_10.r.v).add T5_2.r.v) T1_8.l T2_4.l T3_2.r T4_10.r T5_2.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2266
  | decide +kernel

theorem ok_root_2_10_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_2.l.v).add T4_10.l.v).add T5_2.l.v) T1_8.l T2_4.r T3_2.l T4_10.l T5_2.l suffix2266 = some suffix2266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_2.l.v).add T4_10.l.v).add T5_2.l.v) T1_8.l T2_4.r T3_2.l T4_10.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2266
  | decide +kernel

theorem ok_root_2_10_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_2.l.v).add T4_10.l.v).add T5_2.r.v) T1_8.l T2_4.r T3_2.l T4_10.l T5_2.r suffix2266 = some suffix2267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_2.l.v).add T4_10.l.v).add T5_2.r.v) T1_8.l T2_4.r T3_2.l T4_10.l T5_2.r ([3300157768701539338] ++ tail) = some tail from by
      intro tail
      rfl) suffix2267
  | decide +kernel

theorem ok_root_2_10_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_2.l.v).add T4_10.r.v).add T5_2.l.v) T1_8.l T2_4.r T3_2.l T4_10.r T5_2.l suffix2267 = some suffix2267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_2.l.v).add T4_10.r.v).add T5_2.l.v) T1_8.l T2_4.r T3_2.l T4_10.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2267
  | decide +kernel

theorem ok_root_2_10_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_2.l.v).add T4_10.r.v).add T5_2.r.v) T1_8.l T2_4.r T3_2.l T4_10.r T5_2.r suffix2267 = some suffix2267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_2.l.v).add T4_10.r.v).add T5_2.r.v) T1_8.l T2_4.r T3_2.l T4_10.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2267
  | decide +kernel

theorem ok_root_2_10_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_2.r.v).add T4_10.l.v).add T5_2.l.v) T1_8.l T2_4.r T3_2.r T4_10.l T5_2.l suffix2267 = some suffix2267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_2.r.v).add T4_10.l.v).add T5_2.l.v) T1_8.l T2_4.r T3_2.r T4_10.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2267
  | decide +kernel

theorem ok_root_2_10_2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_2.r.v).add T4_10.l.v).add T5_2.r.v) T1_8.l T2_4.r T3_2.r T4_10.l T5_2.r suffix2267 = some suffix2268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_2.r.v).add T4_10.l.v).add T5_2.r.v) T1_8.l T2_4.r T3_2.r T4_10.l T5_2.r ([4016803515743760606] ++ tail) = some tail from by
      intro tail
      rfl) suffix2268
  | decide +kernel

theorem ok_root_2_10_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_2.r.v).add T4_10.r.v).add T5_2.l.v) T1_8.l T2_4.r T3_2.r T4_10.r T5_2.l suffix2268 = some suffix2268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_2.r.v).add T4_10.r.v).add T5_2.l.v) T1_8.l T2_4.r T3_2.r T4_10.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2268
  | decide +kernel

theorem ok_root_2_10_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_2.r.v).add T4_10.r.v).add T5_2.r.v) T1_8.l T2_4.r T3_2.r T4_10.r T5_2.r suffix2268 = some suffix2268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_2.r.v).add T4_10.r.v).add T5_2.r.v) T1_8.l T2_4.r T3_2.r T4_10.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2268
  | decide +kernel

theorem ok_root_2_10_2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_2.l.v).add T4_10.l.v).add T5_2.l.v) T1_8.r T2_4.l T3_2.l T4_10.l T5_2.l suffix2268 = some suffix2296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_2.l.v).add T4_10.l.v).add T5_2.l.v) T1_8.r T2_4.l T3_2.l T4_10.l T5_2.l ([0, 2202203049262934930, 2877796602080602762, 9, 2876819404029290946, 3800681849212774690, 3656223612499159818, 1769910373421252318, 2715667371909586270, 9, 0, 2273820839572236914, 13, 2400352637738195458, 2418235094701533762, 2336906418098711338, 2886116874898475202, 13, 2039748008233454530, 2166227055451757514, 1, 2606708980182223370, 2805104858247514554, 2642755368808745666, 2921332032038784166, 3557593023204760466, 4367889111425227886, 3772811745121553654] ++ tail) = some tail from by
      intro tail
      rfl) suffix2296
  | decide +kernel

theorem ok_root_2_10_2_b17_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_2.l.l.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.l T3_2.l.l T4_10.l.l T5_2.r.l suffix2297 = some suffix2330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_2.l.l.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.l T3_2.l.l T4_10.l.l T5_2.r.l ([0, 1607780761092246450, 1071764357654449686, 1625575170840497326, 1152371753322184574, 1805939539481152306, 1391608492408507838, 9, 9, 2237809634286905850, 2043, 13, 2192012774781156374, 2454290279345998250, 2043, 2390940816830196458, 2570394375972093022, 1089867095935159630, 350582457426866174, 954758762804293406, 701331141515468798, 1292529525457439942, 602732019287986126, 9, 9, 1859621614771760010, 2087, 1841325740740873342, 1471208135396589494, 2103, 2087, 1976750388340395238, 1966279634919636446] ++ tail) = some tail from by
      intro tail
      rfl) suffix2330
  | decide +kernel

theorem ok_root_2_10_2_b17_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_2.l.l.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.l T3_2.l.l T4_10.l.l T5_2.r.r suffix2330 = some suffix2362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_2.l.l.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.l T3_2.l.l T4_10.l.l T5_2.r.r ([0, 1123614709371624894, 1712140652101237538, 1452201560309136790, 1766315556945787866, 1875391181974199090, 2153317901518387706, 9, 9, 2043, 2513446773905684778, 2280485222086605754, 2043, 2855492136474769458, 2631493975134952098, 2666569409832679826, 456344123498946414, 1261271147287149662, 960826128774045358, 1378610675898645694, 1343439381917555870, 1765595423998589714, 9, 9, 2087, 2143721141363989050, 1811553030412172534, 2062867243607259962, 2043, 2485995004942375218, 2198678455585790922, 2368945248698104434] ++ tail) = some tail from by
      intro tail
      rfl) suffix2362
  | decide +kernel

theorem ok_root_2_10_2_b17_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_2.l.l.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.l T3_2.l.l T4_10.l.r T5_2.r.l suffix2362 = some suffix2363 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_2.l.l.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.l T3_2.l.l T4_10.l.r T5_2.r.l ([2255279119454682438] ++ tail) = some tail from by
      intro tail
      rfl) suffix2363
  | decide +kernel

theorem ok_root_2_10_2_b17_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_2.l.l.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.l T3_2.l.l T4_10.l.r T5_2.r.r suffix2363 = some suffix2364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_2.l.l.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.l T3_2.l.l T4_10.l.r T5_2.r.r ([2262603460329028498] ++ tail) = some tail from by
      intro tail
      rfl) suffix2364
  | decide +kernel

theorem ok_root_2_10_2_b17_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_2.l.r.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.l T3_2.l.r T4_10.l.l T5_2.r.l suffix2364 = some suffix2393 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_2.l.r.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.l T3_2.l.r T4_10.l.l T5_2.r.l ([0, 9, 9, 9, 9, 9, 9, 2742688072894998770, 2099, 9, 9, 9, 9, 9, 9, 1544731589493558310, 1480367388899060910, 9, 9, 9, 9, 2103, 2103, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2393
  | decide +kernel

theorem ok_root_2_10_2_b17_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_2.l.r.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.l T3_2.l.r T4_10.l.l T5_2.r.r suffix2393 = some suffix2422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_2.l.r.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.l T3_2.l.r T4_10.l.l T5_2.r.r ([0, 9, 9, 9, 9, 9, 9, 2043, 3161570184506898266, 9, 9, 9, 9, 9, 9, 1901868396928252642, 2180040999055268330, 9, 9, 9, 9, 2043, 2765218405018163298, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2422
  | decide +kernel

theorem ok_root_2_10_2_b17_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_2.l.r.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.l T3_2.l.r T4_10.l.r T5_2.r.l suffix2422 = some suffix2423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_2.l.r.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.l T3_2.l.r T4_10.l.r T5_2.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2423
  | decide +kernel

theorem ok_root_2_10_2_b17_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_2.l.r.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.l T3_2.l.r T4_10.l.r T5_2.r.r suffix2423 = some suffix2424 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_2.l.r.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.l T3_2.l.r T4_10.l.r T5_2.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2424
  | decide +kernel

theorem ok_root_2_10_2_b17_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_2.l.l.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.r T3_2.l.l T4_10.l.l T5_2.r.l suffix2424 = some suffix2451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_2.l.l.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.r T3_2.l.l T4_10.l.l T5_2.r.l ([0, 13, 2984382427451557986, 13, 2958165672349083650, 3583352381304145706, 13, 3308430493203487090, 13, 13, 4033272539876607338, 13, 2525609002107038114, 2087, 13, 2569514699262925794, 2103, 2087, 2660690601835858562, 3154771552126368782, 13, 3465467143367034834, 13, 3290961454049494914, 4302855198695683626, 13, 3816431253821479130] ++ tail) = some tail from by
      intro tail
      rfl) suffix2451
  | decide +kernel

theorem ok_root_2_10_2_b17_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_2.l.l.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.r T3_2.l.l T4_10.l.l T5_2.r.r suffix2451 = some suffix2479 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_2.l.l.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.r T3_2.l.l T4_10.l.l T5_2.r.r ([0, 3405944848421746634, 3170725720045385586, 5, 3770416172126697074, 3422743053394228890, 3306756464864917698, 5, 4139736592627529130, 5, 4427695049693721714, 3787534297208837482, 3851480570416592666, 2087, 2792239080157206650, 2639889494567811826, 5, 2087, 2999404954910332858, 2954939742073911794, 2855289671976335618, 3796716130312124202, 3233591534728918850, 3324198783062898986, 4066756872919512562, 3368699824038270634, 3571712611202365490, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2479
  | decide +kernel

theorem ok_root_2_10_2_b17_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_2.l.l.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.r T3_2.l.l T4_10.l.r T5_2.r.l suffix2479 = some suffix2480 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_2.l.l.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.r T3_2.l.l T4_10.l.r T5_2.r.l ([3155158572173908890] ++ tail) = some tail from by
      intro tail
      rfl) suffix2480
  | decide +kernel

theorem ok_root_2_10_2_b17_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_2.l.l.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.r T3_2.l.l T4_10.l.r T5_2.r.r suffix2480 = some suffix2481 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_2.l.l.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.r T3_2.l.l T4_10.l.r T5_2.r.r ([3234408591049882250] ++ tail) = some tail from by
      intro tail
      rfl) suffix2481
  | decide +kernel

theorem ok_root_2_10_2_b17_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_2.l.r.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.r T3_2.l.r T4_10.l.l T5_2.r.l suffix2481 = some suffix2514 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_2.l.r.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.r T3_2.l.r T4_10.l.l T5_2.r.l ([0, 3363771113470297874, 4610155683654194410, 3192361648126347474, 3925300830936021114, 21, 4609848992622212086, 9, 9, 21, 4609566552531981230, 3493698203325769570, 4528422206979175970, 21, 21, 21, 21, 2103, 2103, 3039265648810551882, 3397755989447563794, 3864084457159313122, 2111, 9, 9, 3773018137765496402, 4608898530339304626, 3493597048138565698, 4536699751059421066, 21, 4608864157397058518, 21, 4608705508809619018] ++ tail) = some tail from by
      intro tail
      rfl) suffix2514
  | decide +kernel

theorem ok_root_2_10_2_b17_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_2.l.r.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.r T3_2.l.r T4_10.l.l T5_2.r.r suffix2514 = some suffix2547 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_2.l.r.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.r T3_2.l.r T4_10.l.l T5_2.r.r ([0, 4130449776720213290, 3580369366601815538, 3572284700074440658, 3359798391612635034, 4445561614048916478, 3733492007176025434, 9, 9, 4607690179472175982, 3877606624600020194, 4067486793346315826, 5, 4607752275907801830, 3985693281785443418, 4283554511634560338, 3823563600316765674, 2099, 3179549176068904730, 3252019511406098682, 3044441100979574882, 2099, 3350686159326434954, 9, 9, 4219879826904618234, 3481290055089649186, 3814766768644159298, 3350685588263728986, 4400024266997445650, 3607391037791106466, 4057864837831587426, 3472282984210134746] ++ tail) = some tail from by
      intro tail
      rfl) suffix2547
  | decide +kernel

theorem ok_root_2_10_2_b17_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_2.l.r.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.r T3_2.l.r T4_10.l.r T5_2.r.l suffix2547 = some suffix2548 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_2.l.r.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.r T3_2.l.r T4_10.l.r T5_2.r.l ([3537930519258913282] ++ tail) = some tail from by
      intro tail
      rfl) suffix2548
  | decide +kernel

theorem ok_root_2_10_2_b17_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_2.l.r.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.r T3_2.l.r T4_10.l.r T5_2.r.r suffix2548 = some suffix2549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_2.l.r.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.r T3_2.l.r T4_10.l.r T5_2.r.r ([3482445984246020362] ++ tail) = some tail from by
      intro tail
      rfl) suffix2549
  | decide +kernel

theorem ok_root_2_10_2_b17_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_2.l.l.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.l T3_2.l.l T4_10.l.l T5_2.r.l suffix2549 = some suffix2571 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_2.l.l.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.l T3_2.l.l T4_10.l.l T5_2.r.l ([0, 405320347610951526, 142630659480227838, 639508056095608542, 295665780960628734, 673633622878564278, 1238327176291937830, 2087, 1237948943579754262, 1051679668575748094, 2103, 2103, 1292326544519450622, 1398264003795738430, 1, 150997079225946110, 702047655434678270, 636892189026660350, 1, 2103, 2103, 978946252323561470] ++ tail) = some tail from by
      intro tail
      rfl) suffix2571
  | decide +kernel

theorem ok_root_2_10_2_b17_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_2.l.l.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.l T3_2.l.l T4_10.l.l T5_2.r.r suffix2571 = some suffix2601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_2.l.l.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.l T3_2.l.l T4_10.l.l T5_2.r.r ([0, 113565554085257214, 968282497278065918, 492008243434651566, 21, 852077114457185774, 1468182218965425090, 1149564811579202974, 1495414596368628814, 2087, 1891519828745345722, 1342625228185927230, 1783433325658864578, 2103, 2206772000061905370, 1783916882604956886, 2098685522753616610, 5171806821679094, 21, 599612065060093550, 1333127058543737834, 779949082955652726, 1067361208504892934, 1738397613364181762, 905231423756017526, 1621303945433013218, 1549246737723767950, 2017620944728922690, 1405210464857382358, 1900527285370911530] ++ tail) = some tail from by
      intro tail
      rfl) suffix2601
  | decide +kernel

theorem ok_root_2_10_2_b17_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_2.l.l.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.l T3_2.l.l T4_10.l.r T5_2.r.l suffix2601 = some suffix2602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_2.l.l.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.l T3_2.l.l T4_10.l.r T5_2.r.l ([1849063101168738182] ++ tail) = some tail from by
      intro tail
      rfl) suffix2602
  | decide +kernel

theorem ok_root_2_10_2_b17_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_2.l.l.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.l T3_2.l.l T4_10.l.r T5_2.r.r suffix2602 = some suffix2603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_2.l.l.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.l T3_2.l.l T4_10.l.r T5_2.r.r ([1964289153801411902] ++ tail) = some tail from by
      intro tail
      rfl) suffix2603
  | decide +kernel

theorem ok_root_2_10_2_b17_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_2.l.r.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.l T3_2.l.r T4_10.l.l T5_2.r.l suffix2603 = some suffix2630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_2.l.r.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.l T3_2.l.r T4_10.l.l T5_2.r.l ([0, 927738981554171430, 916969590647672382, 9, 9, 9, 9, 2103, 2103, 9, 1938591024438877390, 2202257641480018866, 2103, 9, 9, 333071012378492926, 394121759753809838, 9, 9, 1053804621124378622, 2103, 1183634798793363454, 1514875037351316974, 1535725781056216742, 1974207981337832462, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2630
  | decide +kernel

theorem ok_root_2_10_2_b17_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_2.l.r.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.l T3_2.l.r T4_10.l.l T5_2.r.r suffix2630 = some suffix2657 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_2.l.r.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.l T3_2.l.r T4_10.l.l T5_2.r.r ([0, 1487172725925600262, 1882610193179097770, 9, 9, 9, 9, 2103, 2476988149351774498, 2171384990686313298, 2359894472771959346, 2657528164212021562, 2702168276589770882, 9, 9, 1207747548311112870, 1702536577121786618, 9, 9, 1954571021746158442, 2260815461894846882, 1846809613433289782, 2143721811118381706, 2315122883282623010, 2476988372698241306, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2657
  | decide +kernel

theorem ok_root_2_10_2_b17_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_2.l.r.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.l T3_2.l.r T4_10.l.r T5_2.r.l suffix2657 = some suffix2658 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_2.l.r.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.l T3_2.l.r T4_10.l.r T5_2.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2658
  | decide +kernel

theorem ok_root_2_10_2_b17_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_2.l.r.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.l T3_2.l.r T4_10.l.r T5_2.r.r suffix2658 = some suffix2659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_2.l.r.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.l T3_2.l.r T4_10.l.r T5_2.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2659
  | decide +kernel

theorem ok_root_2_10_2_b17_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_2.l.l.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.r T3_2.l.l T4_10.l.l T5_2.r.l suffix2659 = some suffix2692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_2.l.l.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.r T3_2.l.l T4_10.l.l T5_2.r.l ([0, 2123, 2087, 2147064740304972854, 2055365486568275910, 2103, 2103, 2372433837195332726, 2559496910113078870, 2894398396420786490, 2123, 13, 3126931910450363282, 2123, 2123, 3011430413326739986, 3734491609702595298, 2115, 2115, 1, 1595405898396270590, 2115, 2115, 1849972342544125950, 1946282769717690366, 3144792378517020410, 2115, 2560788975856225242, 2864654844570893894, 2123, 2115, 2894108124470668266, 3323767739587230950] ++ tail) = some tail from by
      intro tail
      rfl) suffix2692
  | decide +kernel


end MUB6Joint.Seed0Native.Slab08_04
