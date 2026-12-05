import MUB6Joint.FirstArithmetic.Parts.Slab02_01.Part000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab02_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_5_6_2_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_5.r.v).add T4_6.l.v).add T5_2.r.v) T1_2.r T2_1.r T3_5.r T4_6.l T5_2.r suffix1127 = some suffix1135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_5.r.v).add T4_6.l.v).add T5_2.r.v) T1_2.r T2_1.r T3_5.r T4_6.l T5_2.r ([0, 5302835170791190, 21, 140429624039549990, 610259738156251666, 6187199907105242, 21, 5233296817974082] ++ tail) = some tail from by
      intro tail
      rfl) suffix1135
  | decide +kernel

theorem ok_root_5_6_2_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_5.r.v).add T4_6.r.v).add T5_2.l.v) T1_2.r T2_1.r T3_5.r T4_6.r T5_2.l suffix1135 = some suffix1147 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_5.r.v).add T4_6.r.v).add T5_2.l.v) T1_2.r T2_1.r T3_5.r T4_6.r T5_2.l ([0, 17, 842180365571816314, 17, 17, 17, 17, 17, 1224987094840723378, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1147
  | decide +kernel

theorem ok_root_5_6_2_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_5.r.v).add T4_6.r.v).add T5_2.r.v) T1_2.r T2_1.r T3_5.r T4_6.r T5_2.r suffix1147 = some suffix1185 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_5.r.v).add T4_6.r.v).add T5_2.r.v) T1_2.r T2_1.r T3_5.r T4_6.r T5_2.r ([0, 13, 5241850938993514, 571965277255199798, 0, 13, 13, 13, 13, 13, 17, 13, 13, 13, 13, 1149077610749213266, 13, 13, 13, 17, 17, 17, 13, 13, 13, 13, 13, 13, 780305808798508754, 13, 13, 13, 17, 13, 1162350915443091538, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1185
  | decide +kernel

theorem ok_root_5_6_2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_2.v).add T2_1.v).add T3_5.v).add T4_6.v).add T5_2.v) T1_2 T2_1 T3_5 T4_6 T5_2 suffix113 = some suffix1185 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_2 T2_1 T3_5 T4_6 T5_2 suffix114 = some suffix1185
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix127)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix121)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix117)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix116)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix115)
            · exact ok_root_5_6_2_b0
            · exact ok_root_5_6_2_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix117)
            · exact ok_root_5_6_2_b2
            · exact ok_root_5_6_2_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix119)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix118)
            · exact ok_root_5_6_2_b4
            · exact ok_root_5_6_2_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix120)
            · exact ok_root_5_6_2_b6
            · exact ok_root_5_6_2_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix123)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix122)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix122)
            · exact ok_root_5_6_2_b8
            · exact ok_root_5_6_2_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix123)
            · exact ok_root_5_6_2_b10
            · exact ok_root_5_6_2_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix125)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix124)
            · exact ok_root_5_6_2_b12
            · exact ok_root_5_6_2_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix126)
            · exact ok_root_5_6_2_b14
            · exact ok_root_5_6_2_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1102)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix589)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix479)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix408)
            · exact ok_root_5_6_2_b16
            · exact ok_root_5_6_2_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix554)
            · exact ok_root_5_6_2_b18
            · exact ok_root_5_6_2_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix887)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix750)
            · exact ok_root_5_6_2_b20
            · exact ok_root_5_6_2_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix987)
            · exact ok_root_5_6_2_b22
            · exact ok_root_5_6_2_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1118)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1110)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1108)
            · exact ok_root_5_6_2_b24
            · exact ok_root_5_6_2_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1115)
            · exact ok_root_5_6_2_b26
            · exact ok_root_5_6_2_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1135)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1127)
            · exact ok_root_5_6_2_b28
            · exact ok_root_5_6_2_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1147)
            · exact ok_root_5_6_2_b30
            · exact ok_root_5_6_2_b31

theorem ok_root_5_6_3 : run_root_5_6 T5_3 suffix1185 = some suffix1189 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_6 T5_3 ([0, 7995156617013474, 1282395592346502898, 1443346504047400802] ++ tail) = some tail from by
      intro tail
      rfl) suffix1189
  | decide +kernel

theorem ok_root_5_6_4 : run_root_5_6 T5_4 suffix1189 = some suffix1189 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_6 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1189
  | decide +kernel

theorem ok_root_5_6_5 : run_root_5_6 T5_5 suffix1189 = some suffix1189 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_6 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1189
  | decide +kernel

theorem ok_root_5_6_6 : run_root_5_6 T5_6 suffix1189 = some suffix1189 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_6 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1189
  | decide +kernel

theorem ok_root_5_6_7 : run_root_5_6 T5_7 suffix1189 = some suffix1189 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_6 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1189
  | decide +kernel

theorem ok_root_5_6_8 : run_root_5_6 T5_8 suffix1189 = some suffix1189 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_6 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1189
  | decide +kernel

theorem ok_root_5_6_9 : run_root_5_6 T5_9 suffix1189 = some suffix1189 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_6 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1189
  | decide +kernel

theorem ok_root_5_6_10 : run_root_5_6 T5_10 suffix1189 = some suffix1189 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_6 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1189
  | decide +kernel

theorem ok_root_5_6_11 : run_root_5_6 T5_11 suffix1189 = some suffix1189 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_6 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1189
  | decide +kernel

theorem ok_root_5_6 : run_root_5 T4_6 suffix93 = some suffix1189 := by
  have h12 : allH [] run_root_5_6 suffix1189 = some suffix1189 := rfl
  have h11 := prepend (f := run_root_5_6) ok_root_5_6_11 h12
  have h10 := prepend (f := run_root_5_6) ok_root_5_6_10 h11
  have h9 := prepend (f := run_root_5_6) ok_root_5_6_9 h10
  have h8 := prepend (f := run_root_5_6) ok_root_5_6_8 h9
  have h7 := prepend (f := run_root_5_6) ok_root_5_6_7 h8
  have h6 := prepend (f := run_root_5_6) ok_root_5_6_6 h7
  have h5 := prepend (f := run_root_5_6) ok_root_5_6_5 h6
  have h4 := prepend (f := run_root_5_6) ok_root_5_6_4 h5
  have h3 := prepend (f := run_root_5_6) ok_root_5_6_3 h4
  have h2 := prepend (f := run_root_5_6) ok_root_5_6_2 h3
  have h1 := prepend (f := run_root_5_6) ok_root_5_6_1 h2
  have h0 := prepend (f := run_root_5_6) ok_root_5_6_0 h1
  exact h0

theorem ok_root_5_7 : run_root_5 T4_7 suffix1189 = some suffix1198 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_7 ([0, 0, 4030729969639949810, 2946066637623337166, 2686102505399870054, 17, 2702168055519397226, 2585936997291615410, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1198
  | decide +kernel

theorem ok_root_5_8 : run_root_5 T4_8 suffix1198 = some suffix1198 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1198
  | decide +kernel

theorem ok_root_5_9 : run_root_5 T4_9 suffix1198 = some suffix1198 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1198
  | decide +kernel

theorem ok_root_5_10 : run_root_5 T4_10 suffix1198 = some suffix1199 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_10 ([3562354764226102818] ++ tail) = some tail from by
      intro tail
      rfl) suffix1199
  | decide +kernel

theorem ok_root_5_11 : run_root_5 T4_11 suffix1199 = some suffix1199 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1199
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix73 = some suffix1199 := by
  have h12 : allH [] run_root_5 suffix1199 = some suffix1199 := rfl
  have h11 := prepend (f := run_root_5) ok_root_5_11 h12
  have h10 := prepend (f := run_root_5) ok_root_5_10 h11
  have h9 := prepend (f := run_root_5) ok_root_5_9 h10
  have h8 := prepend (f := run_root_5) ok_root_5_8 h9
  have h7 := prepend (f := run_root_5) ok_root_5_7 h8
  have h6 := prepend (f := run_root_5) ok_root_5_6 h7
  have h5 := prepend (f := run_root_5) ok_root_5_5 h6
  have h4 := prepend (f := run_root_5) ok_root_5_4 h5
  have h3 := prepend (f := run_root_5) ok_root_5_3 h4
  have h2 := prepend (f := run_root_5) ok_root_5_2 h3
  have h1 := prepend (f := run_root_5) ok_root_5_1 h2
  have h0 := prepend (f := run_root_5) ok_root_5_0 h1
  exact h0

theorem ok_root_6 : run_root T3_6 suffix1199 = some suffix1253 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 0, 0, 0, 21, 0, 0, 21, 21, 5619031167073114, 21, 4660824081210026, 5791035606317690, 6792258233734258, 0, 21, 21, 21, 0, 6090795404087734, 0, 21, 395089504356573190, 7093936089047694, 21, 1515606348314927110, 5641687546923266, 0, 21, 21, 473291376556639490, 0, 21, 5355891656952418, 6311075576382722, 21, 1415849917848478206, 13, 21, 194622353670178514, 21, 1532235422986134518, 13, 21, 951891195890426358, 13, 6618904690606838, 0, 21, 404132093839057742, 439254894106707242, 0, 1794011549151387998, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1253
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_2.v).add T2_1.v).add T3_7.v).add v.v) T1_2 T2_1 T3_7 v L5

noncomputable def run_root_7_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_2.v).add T2_1.v).add T3_7.v).add T4_0.v).add v.v) T1_2 T2_1 T3_7 T4_0 v

theorem ok_root_7_0_0 : run_root_7_0 T5_0 suffix1253 = some suffix1253 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1253
  | decide +kernel

theorem ok_root_7_0_1 : run_root_7_0 T5_1 suffix1253 = some suffix1254 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1254
  | decide +kernel

theorem ok_root_7_0_2 : run_root_7_0 T5_2 suffix1254 = some suffix1471 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_2 ([0, 17, 3377706129703604182, 1, 3054150395386015742, 2900350614362378238, 3332960344097509374, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2026626784050556526, 1783590578926243838, 17, 3359919854958948350, 2990395943895617422, 0, 17, 3607389676050550646, 3616485075965918790, 3098552857489604606, 3517599046173577214, 17, 17, 17, 3359690915386252798, 3886612354564333038, 17, 2684845429499654142, 0, 2981881265770336254, 3351361453387706366, 1, 3045921212620361726, 2730057772298604542, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3351194137833353214, 3599217795606917102, 1, 3361577625340948478, 2982400431121063934, 3054920112058142342, 1, 3001606425683120126, 17, 2738195531983253374, 1, 1, 1, 2450369801276710910, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 17, 2666137715885379398, 1, 1, 1, 2351123158752563198, 1, 1, 3472280412945354662, 4039734274845364142, 3680571698493591550, 3270005088045690878, 0, 4436050534582304102, 4607697854099635430, 3996126638875151758, 4545829675651034646, 4292199030672301870, 4040842606613388590, 3672228104822541934, 4185955120965725990, 17, 3296641405458271226, 3152525234849296038, 3706468018535075782, 2837274080090479798, 3188554996387405134, 2819557825752952830, 3189240250281562110, 4608119844371417114, 4536963214816119002, 4598848126302624098, 4608326371426892010, 13, 4285060702234118546, 17, 3958668881751124490, 4607222343459629546, 17, 3859590749011794202, 3895688451398630194, 4535401908045749018, 13, 0, 13, 3835334058746649902, 13, 3556383560121388526, 13, 1, 3370337835843977214, 1, 1, 2893405038507692030, 13, 1, 13, 13, 3987356935662013066, 13, 3654468794578504474, 13, 17, 2855288197008797638, 2422942657747348982, 0, 17, 17, 2368900243936029950, 17, 17, 1864496973876080038, 2062655511671295566, 17, 17, 17, 17, 17, 17, 2783230902982879818, 17, 2090089070870122494, 0, 1, 2189142695032803326, 1, 1, 1811368116997443582, 1, 1, 1, 1, 1, 1, 1, 3152525167852735494, 2838922074972978206, 2395920146777828630, 2864294421998808494, 2559962256880713182, 17, 1892133810591505558, 17, 1729389029115620274, 1387774521122164174, 2323864290930494670, 17, 2062654842251816750, 0, 17, 1, 1684353469842296366, 1, 17, 17, 1504209150628875782] ++ tail) = some tail from by
      intro tail
      rfl) suffix1471
  | decide +kernel

theorem ok_root_7_0_3_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.l.v).add T4_0.l.v).add T5_3.l.v) T1_2.l T2_1.l T3_7.l T4_0.l T5_3.l suffix1472 = some suffix1473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.l.v).add T4_0.l.v).add T5_3.l.v) T1_2.l T2_1.l T3_7.l T4_0.l T5_3.l ([4211136329185791998] ++ tail) = some tail from by
      intro tail
      rfl) suffix1473
  | decide +kernel

theorem ok_root_7_0_3_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.l.v).add T4_0.l.v).add T5_3.r.v) T1_2.l T2_1.l T3_7.l T4_0.l T5_3.r suffix1473 = some suffix1473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.l.v).add T4_0.l.v).add T5_3.r.v) T1_2.l T2_1.l T3_7.l T4_0.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1473
  | decide +kernel

theorem ok_root_7_0_3_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.l.v).add T4_0.r.v).add T5_3.l.v) T1_2.l T2_1.l T3_7.l T4_0.r T5_3.l suffix1473 = some suffix1474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.l.v).add T4_0.r.v).add T5_3.l.v) T1_2.l T2_1.l T3_7.l T4_0.r T5_3.l ([3797605514356637694] ++ tail) = some tail from by
      intro tail
      rfl) suffix1474
  | decide +kernel

theorem ok_root_7_0_3_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.l.v).add T4_0.r.v).add T5_3.r.v) T1_2.l T2_1.l T3_7.l T4_0.r T5_3.r suffix1474 = some suffix1474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.l.v).add T4_0.r.v).add T5_3.r.v) T1_2.l T2_1.l T3_7.l T4_0.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1474
  | decide +kernel

theorem ok_root_7_0_3_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.r.v).add T4_0.l.v).add T5_3.l.v) T1_2.l T2_1.l T3_7.r T4_0.l T5_3.l suffix1474 = some suffix1475 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.r.v).add T4_0.l.v).add T5_3.l.v) T1_2.l T2_1.l T3_7.r T4_0.l T5_3.l ([3833432034523524862] ++ tail) = some tail from by
      intro tail
      rfl) suffix1475
  | decide +kernel

theorem ok_root_7_0_3_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.r.v).add T4_0.l.v).add T5_3.r.v) T1_2.l T2_1.l T3_7.r T4_0.l T5_3.r suffix1475 = some suffix1475 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.r.v).add T4_0.l.v).add T5_3.r.v) T1_2.l T2_1.l T3_7.r T4_0.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1475
  | decide +kernel

theorem ok_root_7_0_3_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.r.v).add T4_0.r.v).add T5_3.l.v) T1_2.l T2_1.l T3_7.r T4_0.r T5_3.l suffix1475 = some suffix1489 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.r.v).add T4_0.r.v).add T5_3.l.v) T1_2.l T2_1.l T3_7.r T4_0.r T5_3.l ([0, 3288966968154345470, 3672019510108282878, 1, 5, 3037126019792932862, 3253624523443326662, 1, 3010948984698601470, 2711860150265147390, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1489
  | decide +kernel

theorem ok_root_7_0_3_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.r.v).add T4_0.r.v).add T5_3.r.v) T1_2.l T2_1.l T3_7.r T4_0.r T5_3.r suffix1489 = some suffix1490 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.r.v).add T4_0.r.v).add T5_3.r.v) T1_2.l T2_1.l T3_7.r T4_0.r T5_3.r ([4050806024498896622] ++ tail) = some tail from by
      intro tail
      rfl) suffix1490
  | decide +kernel

theorem ok_root_7_0_3_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.l.v).add T4_0.l.v).add T5_3.l.v) T1_2.l T2_1.r T3_7.l T4_0.l T5_3.l suffix1490 = some suffix1490 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.l.v).add T4_0.l.v).add T5_3.l.v) T1_2.l T2_1.r T3_7.l T4_0.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1490
  | decide +kernel

theorem ok_root_7_0_3_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.l.v).add T4_0.l.v).add T5_3.r.v) T1_2.l T2_1.r T3_7.l T4_0.l T5_3.r suffix1490 = some suffix1490 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.l.v).add T4_0.l.v).add T5_3.r.v) T1_2.l T2_1.r T3_7.l T4_0.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1490
  | decide +kernel

theorem ok_root_7_0_3_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.l.v).add T4_0.r.v).add T5_3.l.v) T1_2.l T2_1.r T3_7.l T4_0.r T5_3.l suffix1490 = some suffix1490 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.l.v).add T4_0.r.v).add T5_3.l.v) T1_2.l T2_1.r T3_7.l T4_0.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1490
  | decide +kernel

theorem ok_root_7_0_3_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.l.v).add T4_0.r.v).add T5_3.r.v) T1_2.l T2_1.r T3_7.l T4_0.r T5_3.r suffix1490 = some suffix1490 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.l.v).add T4_0.r.v).add T5_3.r.v) T1_2.l T2_1.r T3_7.l T4_0.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1490
  | decide +kernel

theorem ok_root_7_0_3_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.r.v).add T4_0.l.v).add T5_3.l.v) T1_2.l T2_1.r T3_7.r T4_0.l T5_3.l suffix1490 = some suffix1490 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.r.v).add T4_0.l.v).add T5_3.l.v) T1_2.l T2_1.r T3_7.r T4_0.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1490
  | decide +kernel

theorem ok_root_7_0_3_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.r.v).add T4_0.l.v).add T5_3.r.v) T1_2.l T2_1.r T3_7.r T4_0.l T5_3.r suffix1490 = some suffix1490 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.r.v).add T4_0.l.v).add T5_3.r.v) T1_2.l T2_1.r T3_7.r T4_0.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1490
  | decide +kernel

theorem ok_root_7_0_3_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.r.v).add T4_0.r.v).add T5_3.l.v) T1_2.l T2_1.r T3_7.r T4_0.r T5_3.l suffix1490 = some suffix1491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.r.v).add T4_0.r.v).add T5_3.l.v) T1_2.l T2_1.r T3_7.r T4_0.r T5_3.l ([2018147615943249918] ++ tail) = some tail from by
      intro tail
      rfl) suffix1491
  | decide +kernel

theorem ok_root_7_0_3_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.r.v).add T4_0.r.v).add T5_3.r.v) T1_2.l T2_1.r T3_7.r T4_0.r T5_3.r suffix1491 = some suffix1491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.r.v).add T4_0.r.v).add T5_3.r.v) T1_2.l T2_1.r T3_7.r T4_0.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1491
  | decide +kernel

theorem ok_root_7_0_3_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.l.v).add T4_0.l.v).add T5_3.l.v) T1_2.r T2_1.l T3_7.l T4_0.l T5_3.l suffix1491 = some suffix1492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.l.v).add T4_0.l.v).add T5_3.l.v) T1_2.r T2_1.l T3_7.l T4_0.l T5_3.l ([4075764509910658510] ++ tail) = some tail from by
      intro tail
      rfl) suffix1492
  | decide +kernel

theorem ok_root_7_0_3_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.l.v).add T4_0.l.v).add T5_3.r.v) T1_2.r T2_1.l T3_7.l T4_0.l T5_3.r suffix1492 = some suffix1493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.l.v).add T4_0.l.v).add T5_3.r.v) T1_2.r T2_1.l T3_7.l T4_0.l T5_3.r ([4607779153583983630] ++ tail) = some tail from by
      intro tail
      rfl) suffix1493
  | decide +kernel

theorem ok_root_7_0_3_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.l.v).add T4_0.r.v).add T5_3.l.v) T1_2.r T2_1.l T3_7.l T4_0.r T5_3.l suffix1493 = some suffix1494 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.l.v).add T4_0.r.v).add T5_3.l.v) T1_2.r T2_1.l T3_7.l T4_0.r T5_3.l ([4454207539613204478] ++ tail) = some tail from by
      intro tail
      rfl) suffix1494
  | decide +kernel

theorem ok_root_7_0_3_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.l.v).add T4_0.r.v).add T5_3.r.v) T1_2.r T2_1.l T3_7.l T4_0.r T5_3.r suffix1494 = some suffix1495 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.l.v).add T4_0.r.v).add T5_3.r.v) T1_2.r T2_1.l T3_7.l T4_0.r T5_3.r ([4113249533519993738] ++ tail) = some tail from by
      intro tail
      rfl) suffix1495
  | decide +kernel

theorem ok_root_7_0_3_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.r.v).add T4_0.l.v).add T5_3.l.v) T1_2.r T2_1.l T3_7.r T4_0.l T5_3.l suffix1495 = some suffix1511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.r.v).add T4_0.l.v).add T5_3.l.v) T1_2.r T2_1.l T3_7.r T4_0.l T5_3.l ([0, 4192910712640860158, 4175600285015461374, 3599350295347842566, 3626860325382589558, 17, 3161534085691248310, 3490789654002027982, 4273922523997351126, 4607541143492701146, 4283307808418376950, 4184950334330227458, 17, 17, 3332670666023201738, 3904628221725616994] ++ tail) = some tail from by
      intro tail
      rfl) suffix1511
  | decide +kernel

theorem ok_root_7_0_3_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.r.v).add T4_0.l.v).add T5_3.r.v) T1_2.r T2_1.l T3_7.r T4_0.l T5_3.r suffix1511 = some suffix1513 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.r.v).add T4_0.l.v).add T5_3.r.v) T1_2.r T2_1.l T3_7.r T4_0.l T5_3.r ([0, 4194410867382692226] ++ tail) = some tail from by
      intro tail
      rfl) suffix1513
  | decide +kernel

theorem ok_root_7_0_3_b22_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.l T3_7.r.l T4_0.r.l T5_3.l.l suffix1514 = some suffix1515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.l T3_7.r.l T4_0.r.l T5_3.l.l ([3788439667340578814] ++ tail) = some tail from by
      intro tail
      rfl) suffix1515
  | decide +kernel

theorem ok_root_7_0_3_b22_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.l T3_7.r.l T4_0.r.l T5_3.l.r suffix1515 = some suffix1516 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.l T3_7.r.l T4_0.r.l T5_3.l.r ([4329131536311681022] ++ tail) = some tail from by
      intro tail
      rfl) suffix1516
  | decide +kernel

theorem ok_root_7_0_3_b22_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.l T3_7.r.l T4_0.r.r T5_3.l.l suffix1516 = some suffix1517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.l T3_7.r.l T4_0.r.r T5_3.l.l ([3433477448808202238] ++ tail) = some tail from by
      intro tail
      rfl) suffix1517
  | decide +kernel

theorem ok_root_7_0_3_b22_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.l T3_7.r.l T4_0.r.r T5_3.l.r suffix1517 = some suffix1518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.l T3_7.r.l T4_0.r.r T5_3.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1518
  | decide +kernel

theorem ok_root_7_0_3_b22_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.l T3_7.r.r T4_0.r.l T5_3.l.l suffix1518 = some suffix1551 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.l T3_7.r.r T4_0.r.l T5_3.l.l ([0, 2883933383784812318, 2956219770730442310, 1, 2983812822583169022, 2623032468653289014, 9, 1, 2686733619700551446, 1, 2541194263419572118, 1, 1, 1, 9, 1, 1, 3563703844907339366, 3555039890848730470, 3609548498033528830, 3862022987566862326, 3091274570677103990, 3127523424640257206, 3200011340040916910, 3236207554884939374, 3017586031637172222, 3144232256170987230, 2793483048490455038, 3036950287246249982, 2631059221364117174, 2748553085447605670, 2487634123273752574, 2713069362727374838] ++ tail) = some tail from by
      intro tail
      rfl) suffix1551
  | decide +kernel

theorem ok_root_7_0_3_b22_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.l T3_7.r.r T4_0.r.l T5_3.l.r suffix1551 = some suffix1552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.l T3_7.r.r T4_0.r.l T5_3.l.r ([3717284015621230166] ++ tail) = some tail from by
      intro tail
      rfl) suffix1552
  | decide +kernel

theorem ok_root_7_0_3_b22_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.l T3_7.r.r T4_0.r.r T5_3.l.l suffix1552 = some suffix1585 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.l T3_7.r.r T4_0.r.r T5_3.l.l ([0, 1, 1, 1, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3407756877881532414, 3646702954934755326, 1, 5, 3056643361047715838, 3282056648965373950, 1, 5, 1, 2857729411665756158, 1, 5, 1, 2551739774709653502, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1585
  | decide +kernel

theorem ok_root_7_0_3_b22_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.l T3_7.r.r T4_0.r.r T5_3.l.r suffix1585 = some suffix1586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.l T3_7.r.r T4_0.r.r T5_3.l.r ([3546833059343278078] ++ tail) = some tail from by
      intro tail
      rfl) suffix1586
  | decide +kernel

theorem ok_root_7_0_3_b22_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.r T3_7.r.l T4_0.r.l T5_3.l.l suffix1586 = some suffix1587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.r T3_7.r.l T4_0.r.l T5_3.l.l ([3107490779578773470] ++ tail) = some tail from by
      intro tail
      rfl) suffix1587
  | decide +kernel

theorem ok_root_7_0_3_b22_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.r T3_7.r.l T4_0.r.l T5_3.l.r suffix1587 = some suffix1588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.r T3_7.r.l T4_0.r.l T5_3.l.r ([3634614614971359230] ++ tail) = some tail from by
      intro tail
      rfl) suffix1588
  | decide +kernel

theorem ok_root_7_0_3_b22_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.r T3_7.r.l T4_0.r.r T5_3.l.l suffix1588 = some suffix1589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.r T3_7.r.l T4_0.r.r T5_3.l.l ([2721104561577730046] ++ tail) = some tail from by
      intro tail
      rfl) suffix1589
  | decide +kernel

theorem ok_root_7_0_3_b22_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.r T3_7.r.l T4_0.r.r T5_3.l.r suffix1589 = some suffix1590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.r T3_7.r.l T4_0.r.r T5_3.l.r ([3099781116123422558] ++ tail) = some tail from by
      intro tail
      rfl) suffix1590
  | decide +kernel

theorem ok_root_7_0_3_b22_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.r T3_7.r.r T4_0.r.l T5_3.l.l suffix1590 = some suffix1619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.r T3_7.r.r T4_0.r.l T5_3.l.l ([0, 1, 1991082702046318590, 1, 1, 1, 1802336094665633750, 1, 1, 1, 1, 1, 1, 17, 2422944404083363518, 2009017442841260030, 2243459847235997694, 1954570016799113078, 2180101910280662830, 1748239663923138558, 1964667669779075070, 17, 17, 17, 1567260707745935278, 17, 1630311187670281790, 1, 1279364642743037950] ++ tail) = some tail from by
      intro tail
      rfl) suffix1619
  | decide +kernel

theorem ok_root_7_0_3_b22_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.r T3_7.r.r T4_0.r.l T5_3.l.r suffix1619 = some suffix1620 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.r T3_7.r.r T4_0.r.l T5_3.l.r ([3270429974793285630] ++ tail) = some tail from by
      intro tail
      rfl) suffix1620
  | decide +kernel

theorem ok_root_7_0_3_b22_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.r T3_7.r.r T4_0.r.r T5_3.l.l suffix1620 = some suffix1648 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.r T3_7.r.r T4_0.r.r T5_3.l.l ([0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2109305762710560766, 1, 1, 1, 1839415248597192702, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1648
  | decide +kernel

theorem ok_root_7_0_3_b22_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.r T3_7.r.r T4_0.r.r T5_3.l.r suffix1648 = some suffix1670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.r T3_7.r.r T4_0.r.r T5_3.l.r ([0, 1, 5, 1, 1, 1, 2316708994414526462, 5, 5, 5, 2037802476334161918, 2227182530615500798, 1948451351755374590, 5, 1622385556653522942, 5, 5, 5, 1361524223454261246, 1532881040204443646, 1, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1670
  | decide +kernel

theorem ok_root_7_0_3_b22_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.l T3_7.r.l T4_0.r.l T5_3.l.l suffix1670 = some suffix1671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.l T3_7.r.l T4_0.r.l T5_3.l.l ([4607443442393902846] ++ tail) = some tail from by
      intro tail
      rfl) suffix1671
  | decide +kernel

theorem ok_root_7_0_3_b22_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.l T3_7.r.l T4_0.r.l T5_3.l.r suffix1671 = some suffix1672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.l T3_7.r.l T4_0.r.l T5_3.l.r ([4608147773891542206] ++ tail) = some tail from by
      intro tail
      rfl) suffix1672
  | decide +kernel

theorem ok_root_7_0_3_b22_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.l T3_7.r.l T4_0.r.r T5_3.l.l suffix1672 = some suffix1673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.l T3_7.r.l T4_0.r.r T5_3.l.l ([4338313203407749118] ++ tail) = some tail from by
      intro tail
      rfl) suffix1673
  | decide +kernel

theorem ok_root_7_0_3_b22_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.l T3_7.r.l T4_0.r.r T5_3.l.r suffix1673 = some suffix1674 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.l T3_7.r.l T4_0.r.r T5_3.l.r ([4077677077086608558] ++ tail) = some tail from by
      intro tail
      rfl) suffix1674
  | decide +kernel

theorem ok_root_7_0_3_b22_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.l T3_7.r.r T4_0.r.l T5_3.l.l suffix1674 = some suffix1706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.l T3_7.r.r T4_0.r.l T5_3.l.l ([0, 4608217214119218230, 4608626558652222362, 4609276392437665102, 4609593498194373758, 3897216044081449990, 3816476998288075594, 4411504941456092838, 4231607865440939294, 3688454735690329182, 4201865333023952102, 4202216069711695870, 4608015359597047742, 3472589841755356486, 3459730116965198878, 531, 531, 21, 4609302635699046530, 21, 4608722590439168138, 4609048376358291506, 4609610292083755346, 4609857020510537946, 4300943736100182082, 4607434998531622898, 4607891344208243010, 4608397510004443330, 4427044421652732146, 4607663670212114562, 531, 531] ++ tail) = some tail from by
      intro tail
      rfl) suffix1706
  | decide +kernel

theorem ok_root_7_0_3_b22_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.l T3_7.r.r T4_0.r.l T5_3.l.r suffix1706 = some suffix1734 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.l T3_7.r.r T4_0.r.l T5_3.l.r ([0, 21, 21, 4609840145121663954, 21, 3780677105845889714, 9, 4141712194185735190, 4123856408818289498, 4220460445328608278, 4202921181870877514, 4608627057185693262, 4609075949903420702, 3464651659859831650, 3491972427865778882, 531, 3735826214071782470, 21, 4610077283420162154, 21, 21, 21, 4608802465013786698, 21, 4608182914368206858, 4608592155922638714, 531, 4609506409075836986] ++ tail) = some tail from by
      intro tail
      rfl) suffix1734
  | decide +kernel

theorem ok_root_7_0_3_b22_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.l T3_7.r.r T4_0.r.r T5_3.l.l suffix1734 = some suffix1766 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.l T3_7.r.r T4_0.r.r T5_3.l.l ([0, 4286063457021025694, 4520519227366448462, 3628955941237431438, 5, 3980113350729981566, 4548103464810716990, 3521212382548524462, 3656452647503797558, 3753531063721443326, 3889026539760656070, 3074393664101817694, 3155573154202524806, 531, 531, 2921715169761435438, 3056920361955237374, 4321863556309948714, 4610366748565838058, 4214573211964168570, 4105919472069847498, 4529622874575567266, 13, 4007583550454249978, 4510082355474143858, 4609531446615783890, 3835562758485580466, 3799648842853390850, 531, 531, 3547596264558754602, 3863204600265841402] ++ tail) = some tail from by
      intro tail
      rfl) suffix1766
  | decide +kernel

theorem ok_root_7_0_3_b22_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.l T3_7.r.r T4_0.r.r T5_3.l.r suffix1766 = some suffix1796 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.l T3_7.r.r T4_0.r.r T5_3.l.r ([0, 4367458962300214318, 5, 5, 4611312713019219518, 4476187656048352470, 5, 5, 3853253250094472534, 5, 5, 5, 531, 3926054361897115158, 3147045487324962046, 5, 21, 5, 4610872754953771298, 4610996286677096594, 4296121892756003258, 5, 4609830968700918074, 4610068828066420898, 5, 5, 531, 4610543713171888426, 3827211537047624234, 3782193553673820530] ++ tail) = some tail from by
      intro tail
      rfl) suffix1796
  | decide +kernel

theorem ok_root_7_0_3_b22_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.r T3_7.r.l T4_0.r.l T5_3.l.l suffix1796 = some suffix1797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.r T3_7.r.l T4_0.r.l T5_3.l.l ([3296641749784226982] ++ tail) = some tail from by
      intro tail
      rfl) suffix1797
  | decide +kernel

theorem ok_root_7_0_3_b22_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.r T3_7.r.l T4_0.r.l T5_3.l.r suffix1797 = some suffix1798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.r T3_7.r.l T4_0.r.l T5_3.l.r ([3850584924555054182] ++ tail) = some tail from by
      intro tail
      rfl) suffix1798
  | decide +kernel

theorem ok_root_7_0_3_b22_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.r T3_7.r.l T4_0.r.r T5_3.l.l suffix1798 = some suffix1799 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.r T3_7.r.l T4_0.r.r T5_3.l.l ([3404727824001794022] ++ tail) = some tail from by
      intro tail
      rfl) suffix1799
  | decide +kernel

theorem ok_root_7_0_3_b22_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.r T3_7.r.l T4_0.r.r T5_3.l.r suffix1799 = some suffix1800 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.r T3_7.r.l T4_0.r.r T5_3.l.r ([3509234711601880278] ++ tail) = some tail from by
      intro tail
      rfl) suffix1800
  | decide +kernel

theorem ok_root_7_0_3_b22_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.r T3_7.r.r T4_0.r.l T5_3.l.l suffix1800 = some suffix1830 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.r T3_7.r.r T4_0.r.l T5_3.l.l ([0, 17, 2900325565794560922, 2630109193761303942, 3801045380243872874, 2504008738226224166, 2747203358068743310, 531, 531, 17, 17, 2089677874207566998, 17, 17, 1639317876951878918, 1774426101610220926, 17, 17, 3260612626885233066, 4400023371112835414, 3017418684054706418, 3305649248765556946, 531, 531, 17, 17, 17, 17, 2197763836112325122, 531] ++ tail) = some tail from by
      intro tail
      rfl) suffix1830
  | decide +kernel

theorem ok_root_7_0_3_b22_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.r T3_7.r.r T4_0.r.l T5_3.l.r suffix1830 = some suffix1862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.r T3_7.r.r T4_0.r.l T5_3.l.r ([0, 3161534575703305178, 3481290436556246030, 3422743345625476894, 4003760967372316670, 2981610625248017542, 3072192782600457138, 531, 3135731296120843742, 17, 2269822086641855734, 2476987961248034134, 2224786209785236434, 13, 1936556005549035030, 2143722017350938302, 3652426523478853714, 4012714742457665522, 4192858187216226666, 4607462332129716458, 3670441067183143058, 4138815775726376986, 531, 531, 17, 17, 2783232036727622058, 3026426661225597322, 2675145833786226922, 2864297236868700338, 531, 555] ++ tail) = some tail from by
      intro tail
      rfl) suffix1862
  | decide +kernel

theorem ok_root_7_0_3_b22_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.r T3_7.r.r T4_0.r.r T5_3.l.l suffix1862 = some suffix1895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.r T3_7.r.r T4_0.r.r T5_3.l.l ([0, 2513736316903776254, 2847345959875493886, 1, 2551387735461993918, 531, 531, 1, 2254519518191689598, 1585274459124076270, 1765418718853124046, 1, 1667627528178638806, 1112563735200559102, 531, 1, 1298728190944436222, 3760511134701821030, 4526299160516762782, 3145457240811510786, 3235855113448856330, 531, 531, 2938695805608926622, 531, 2269821104784403258, 2513015682121509722, 2108438637179362502, 2378839495941299438, 535, 531, 1568068160056893014, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix1895
  | decide +kernel

theorem ok_root_7_0_3_b22_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.r T3_7.r.r T4_0.r.r T5_3.l.r suffix1895 = some suffix1928 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.r T3_7.r.r T4_0.r.r T5_3.l.r ([0, 3144983997646380926, 3235495949245619670, 5, 5, 531, 531, 531, 5, 2026865219049521150, 2306378915813498878, 1974268203945172622, 5, 531, 1883594712469569534, 1533205839895191550, 1830751381351309038, 4607927851784989130, 4167564627162438098, 3290136138106280522, 5, 531, 531, 531, 539, 2828267930789051274, 3251606695071513514, 2604534245732916170, 5, 531, 539, 535, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix1928
  | decide +kernel

theorem ok_root_7_0_3_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.r.v).add T4_0.r.v).add T5_3.l.v) T1_2.r T2_1.l T3_7.r T4_0.r T5_3.l suffix1513 = some suffix1928 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_2.r T2_1.l T3_7.r T4_0.r T5_3.l suffix1514 = some suffix1928
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1670)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1586)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1518)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1516)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1515)
            · exact ok_root_7_0_3_b22_b0
            · exact ok_root_7_0_3_b22_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1517)
            · exact ok_root_7_0_3_b22_b2
            · exact ok_root_7_0_3_b22_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1552)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1551)
            · exact ok_root_7_0_3_b22_b4
            · exact ok_root_7_0_3_b22_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1585)
            · exact ok_root_7_0_3_b22_b6
            · exact ok_root_7_0_3_b22_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1590)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1588)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1587)
            · exact ok_root_7_0_3_b22_b8
            · exact ok_root_7_0_3_b22_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1589)
            · exact ok_root_7_0_3_b22_b10
            · exact ok_root_7_0_3_b22_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1620)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1619)
            · exact ok_root_7_0_3_b22_b12
            · exact ok_root_7_0_3_b22_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1648)
            · exact ok_root_7_0_3_b22_b14
            · exact ok_root_7_0_3_b22_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1796)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1674)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1672)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1671)
            · exact ok_root_7_0_3_b22_b16
            · exact ok_root_7_0_3_b22_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1673)
            · exact ok_root_7_0_3_b22_b18
            · exact ok_root_7_0_3_b22_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1734)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1706)
            · exact ok_root_7_0_3_b22_b20
            · exact ok_root_7_0_3_b22_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1766)
            · exact ok_root_7_0_3_b22_b22
            · exact ok_root_7_0_3_b22_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1800)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1798)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1797)
            · exact ok_root_7_0_3_b22_b24
            · exact ok_root_7_0_3_b22_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1799)
            · exact ok_root_7_0_3_b22_b26
            · exact ok_root_7_0_3_b22_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1862)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1830)
            · exact ok_root_7_0_3_b22_b28
            · exact ok_root_7_0_3_b22_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1895)
            · exact ok_root_7_0_3_b22_b30
            · exact ok_root_7_0_3_b22_b31


end MUB6Joint.Seed0Native.Slab02_01
