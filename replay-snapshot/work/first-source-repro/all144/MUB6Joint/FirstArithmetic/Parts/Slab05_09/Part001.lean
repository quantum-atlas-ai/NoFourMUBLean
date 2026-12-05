import MUB6Joint.FirstArithmetic.Parts.Slab05_09.Part000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab05_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_1_0_8_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.r.v).add T4_0.r.v).add T5_8.l.v) T1_5.r T2_9.r T3_1.r T4_0.r T5_8.l suffix1040 = some suffix1045 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.r.v).add T4_0.r.v).add T5_8.l.v) T1_5.r T2_9.r T3_1.r T4_0.r T5_8.l ([0, 21, 224562419692892166, 21, 8054483648705746] ++ tail) = some tail from by
      intro tail
      rfl) suffix1045
  | decide +kernel

theorem ok_root_1_0_8_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.r.v).add T4_0.r.v).add T5_8.r.v) T1_5.r T2_9.r T3_1.r T4_0.r T5_8.r suffix1045 = some suffix1061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.r.v).add T4_0.r.v).add T5_8.r.v) T1_5.r T2_9.r T3_1.r T4_0.r T5_8.r ([0, 21, 21, 6961685214081062, 5994381168579690, 21, 21, 7629110455911406, 7048851691718250, 21, 5711977892223242, 21, 21, 7294171324028834, 6810746942851394, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1061
  | decide +kernel

theorem ok_root_1_0_8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_5.v).add T2_9.v).add T3_1.v).add T4_0.v).add T5_8.v) T1_5 T2_9 T3_1 T4_0 T5_8 suffix33 = some suffix1061 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_5 T2_9 T3_1 T4_0 T5_8 suffix34 = some suffix1061
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix358)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix119)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix40)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix40)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix38)
            · exact ok_root_1_0_8_b0
            · exact ok_root_1_0_8_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix40)
            · exact ok_root_1_0_8_b2
            · exact ok_root_1_0_8_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix119)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix45)
            · exact ok_root_1_0_8_b4
            · exact ok_root_1_0_8_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix119)
            · exact ok_root_1_0_8_b6
            · exact ok_root_1_0_8_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix142)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix140)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix133)
            · exact ok_root_1_0_8_b8
            · exact ok_root_1_0_8_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix141)
            · exact ok_root_1_0_8_b10
            · exact ok_root_1_0_8_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix351)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix157)
            · exact ok_root_1_0_8_b12
            · exact ok_root_1_0_8_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix352)
            · exact ok_root_1_0_8_b14
            · exact ok_root_1_0_8_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix461)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix360)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix360)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix359)
            · exact ok_root_1_0_8_b16
            · exact ok_root_1_0_8_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix360)
            · exact ok_root_1_0_8_b18
            · exact ok_root_1_0_8_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix461)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix365)
            · exact ok_root_1_0_8_b20
            · exact ok_root_1_0_8_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix461)
            · exact ok_root_1_0_8_b22
            · exact ok_root_1_0_8_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix484)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix482)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix474)
            · exact ok_root_1_0_8_b24
            · exact ok_root_1_0_8_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix483)
            · exact ok_root_1_0_8_b26
            · exact ok_root_1_0_8_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1040)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix538)
            · exact ok_root_1_0_8_b28
            · exact ok_root_1_0_8_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1045)
            · exact ok_root_1_0_8_b30
            · exact ok_root_1_0_8_b31

theorem ok_root_1_0_9_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.l.v).add T4_0.l.v).add T5_9.l.v) T1_5.l T2_9.l T3_1.l T4_0.l T5_9.l suffix1062 = some suffix1062 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.l.v).add T4_0.l.v).add T5_9.l.v) T1_5.l T2_9.l T3_1.l T4_0.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1062
  | decide +kernel

theorem ok_root_1_0_9_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.l.v).add T4_0.l.v).add T5_9.r.v) T1_5.l T2_9.l T3_1.l T4_0.l T5_9.r suffix1062 = some suffix1062 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.l.v).add T4_0.l.v).add T5_9.r.v) T1_5.l T2_9.l T3_1.l T4_0.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1062
  | decide +kernel

theorem ok_root_1_0_9_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.l.v).add T4_0.r.v).add T5_9.l.v) T1_5.l T2_9.l T3_1.l T4_0.r T5_9.l suffix1062 = some suffix1062 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.l.v).add T4_0.r.v).add T5_9.l.v) T1_5.l T2_9.l T3_1.l T4_0.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1062
  | decide +kernel

theorem ok_root_1_0_9_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.l.v).add T4_0.r.v).add T5_9.r.v) T1_5.l T2_9.l T3_1.l T4_0.r T5_9.r suffix1062 = some suffix1062 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.l.v).add T4_0.r.v).add T5_9.r.v) T1_5.l T2_9.l T3_1.l T4_0.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1062
  | decide +kernel

theorem ok_root_1_0_9_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.r.v).add T4_0.l.v).add T5_9.l.v) T1_5.l T2_9.l T3_1.r T4_0.l T5_9.l suffix1062 = some suffix1079 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.r.v).add T4_0.l.v).add T5_9.l.v) T1_5.l T2_9.l T3_1.r T4_0.l T5_9.l ([0, 3245103014251925790, 3932310974406648914, 2146303868878915162, 0, 3645228412757217286, 13, 13, 3661857502911513326, 2226805712537224642, 13, 3527607133511541302, 3459965178002818074, 2937173787535336150, 13, 3500497574329996946, 2577088127476671494] ++ tail) = some tail from by
      intro tail
      rfl) suffix1079
  | decide +kernel

theorem ok_root_1_0_9_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.r.v).add T4_0.l.v).add T5_9.r.v) T1_5.l T2_9.l T3_1.r T4_0.l T5_9.r suffix1079 = some suffix1079 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.r.v).add T4_0.l.v).add T5_9.r.v) T1_5.l T2_9.l T3_1.r T4_0.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1079
  | decide +kernel

theorem ok_root_1_0_9_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.r.v).add T4_0.r.v).add T5_9.l.v) T1_5.l T2_9.l T3_1.r T4_0.r T5_9.l suffix1079 = some suffix1079 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.r.v).add T4_0.r.v).add T5_9.l.v) T1_5.l T2_9.l T3_1.r T4_0.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1079
  | decide +kernel

theorem ok_root_1_0_9_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.r.v).add T4_0.r.v).add T5_9.r.v) T1_5.l T2_9.l T3_1.r T4_0.r T5_9.r suffix1079 = some suffix1079 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.r.v).add T4_0.r.v).add T5_9.r.v) T1_5.l T2_9.l T3_1.r T4_0.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1079
  | decide +kernel

theorem ok_root_1_0_9_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.l.v).add T4_0.l.v).add T5_9.l.v) T1_5.l T2_9.r T3_1.l T4_0.l T5_9.l suffix1079 = some suffix1080 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.l.v).add T4_0.l.v).add T5_9.l.v) T1_5.l T2_9.r T3_1.l T4_0.l T5_9.l ([926941076198397890] ++ tail) = some tail from by
      intro tail
      rfl) suffix1080
  | decide +kernel

theorem ok_root_1_0_9_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.l.v).add T4_0.l.v).add T5_9.r.v) T1_5.l T2_9.r T3_1.l T4_0.l T5_9.r suffix1080 = some suffix1080 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.l.v).add T4_0.l.v).add T5_9.r.v) T1_5.l T2_9.r T3_1.l T4_0.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1080
  | decide +kernel

theorem ok_root_1_0_9_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.l.v).add T4_0.r.v).add T5_9.l.v) T1_5.l T2_9.r T3_1.l T4_0.r T5_9.l suffix1080 = some suffix1080 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.l.v).add T4_0.r.v).add T5_9.l.v) T1_5.l T2_9.r T3_1.l T4_0.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1080
  | decide +kernel

theorem ok_root_1_0_9_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.l.v).add T4_0.r.v).add T5_9.r.v) T1_5.l T2_9.r T3_1.l T4_0.r T5_9.r suffix1080 = some suffix1080 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.l.v).add T4_0.r.v).add T5_9.r.v) T1_5.l T2_9.r T3_1.l T4_0.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1080
  | decide +kernel

theorem ok_root_1_0_9_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.r.v).add T4_0.l.v).add T5_9.l.v) T1_5.l T2_9.r T3_1.r T4_0.l T5_9.l suffix1080 = some suffix1160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.r.v).add T4_0.l.v).add T5_9.l.v) T1_5.l T2_9.r T3_1.r T4_0.l T5_9.l ([0, 2102116670943269914, 2840403347431756278, 2326518224445419814, 5, 1903874742604009838, 1480536384648771266, 889913922949547650, 0, 2317950829371528006, 3434491418956050438, 3371247492703195662, 2974499983384743942, 13, 5, 1687657988074230630, 2921616875827761830, 2705198636597293062, 2740998717753528822, 1858416540983670250, 2002338214878705418, 1605546458882704818, 3362179012570100078, 3280876724497314766, 2658817026177770062, 2676690686997423114, 1543995385951819418, 5, 1133548107637405162, 1336007780561696506, 2723537648202290174, 2732281058920764794, 2263652547690836422, 2344453457882387430, 2911625337823565506, 0, 13, 2317326307547738142, 13, 2280066056701616854, 13, 1006840387661620658, 1866596908493251190, 1956492978953602066, 1649993117721314014, 13, 2226242763522790994, 990149483356493738, 53005254782613290, 0, 5, 2372384515596227222, 5, 738106260003493538, 5, 2390618133166560682, 1922165350347052022, 2038955552473617762, 5, 1778331014494426538, 5, 0, 1070906731942654870, 1975971824915206150, 2092779498943549950, 431246050864109066, 692230528686503690, 394658701888562642, 1309276455146230310, 1498119775908598802, 1132941178083484318, 1272332863963046954, 8734244092344018, 5, 21, 1116337796970189830, 1318656800978900338, 440490745682883206, 710368073391387730, 1569737565236426402] ++ tail) = some tail from by
      intro tail
      rfl) suffix1160
  | decide +kernel

theorem ok_root_1_0_9_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.r.v).add T4_0.l.v).add T5_9.r.v) T1_5.l T2_9.r T3_1.r T4_0.l T5_9.r suffix1160 = some suffix1161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.r.v).add T4_0.l.v).add T5_9.r.v) T1_5.l T2_9.r T3_1.r T4_0.l T5_9.r ([2577945128614238474] ++ tail) = some tail from by
      intro tail
      rfl) suffix1161
  | decide +kernel

theorem ok_root_1_0_9_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.r.v).add T4_0.r.v).add T5_9.l.v) T1_5.l T2_9.r T3_1.r T4_0.r T5_9.l suffix1161 = some suffix1165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.r.v).add T4_0.r.v).add T5_9.l.v) T1_5.l T2_9.r T3_1.r T4_0.r T5_9.l ([0, 1217462835699778550, 286150099184632858, 925063111714653794] ++ tail) = some tail from by
      intro tail
      rfl) suffix1165
  | decide +kernel

theorem ok_root_1_0_9_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.r.v).add T4_0.r.v).add T5_9.r.v) T1_5.l T2_9.r T3_1.r T4_0.r T5_9.r suffix1165 = some suffix1165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.r.v).add T4_0.r.v).add T5_9.r.v) T1_5.l T2_9.r T3_1.r T4_0.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1165
  | decide +kernel

theorem ok_root_1_0_9_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.l.v).add T4_0.l.v).add T5_9.l.v) T1_5.r T2_9.l T3_1.l T4_0.l T5_9.l suffix1165 = some suffix1165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.l.v).add T4_0.l.v).add T5_9.l.v) T1_5.r T2_9.l T3_1.l T4_0.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1165
  | decide +kernel

theorem ok_root_1_0_9_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.l.v).add T4_0.l.v).add T5_9.r.v) T1_5.r T2_9.l T3_1.l T4_0.l T5_9.r suffix1165 = some suffix1165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.l.v).add T4_0.l.v).add T5_9.r.v) T1_5.r T2_9.l T3_1.l T4_0.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1165
  | decide +kernel

theorem ok_root_1_0_9_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.l.v).add T4_0.r.v).add T5_9.l.v) T1_5.r T2_9.l T3_1.l T4_0.r T5_9.l suffix1165 = some suffix1165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.l.v).add T4_0.r.v).add T5_9.l.v) T1_5.r T2_9.l T3_1.l T4_0.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1165
  | decide +kernel

theorem ok_root_1_0_9_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.l.v).add T4_0.r.v).add T5_9.r.v) T1_5.r T2_9.l T3_1.l T4_0.r T5_9.r suffix1165 = some suffix1165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.l.v).add T4_0.r.v).add T5_9.r.v) T1_5.r T2_9.l T3_1.l T4_0.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1165
  | decide +kernel

theorem ok_root_1_0_9_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.r.v).add T4_0.l.v).add T5_9.l.v) T1_5.r T2_9.l T3_1.r T4_0.l T5_9.l suffix1165 = some suffix1197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.r.v).add T4_0.l.v).add T5_9.l.v) T1_5.r T2_9.l T3_1.r T4_0.l T5_9.l ([0, 4021722683529898130, 1821780803183380922, 0, 2243768976962898026, 3422744277500732994, 3341679501320603538, 2864297812494980666, 1830198673450027202, 1938197103534565786, 1631538912929794058, 1391, 3252197061812037522, 2666386063151130018, 2657343679406655242, 9, 9, 2621103062851647666, 9, 9, 1225902684418210538, 1342969886433799026, 1379, 2810641411851774874, 2332873012899404074, 2323865865133693474, 3805550365388942162, 2422945255128975330, 17, 3054424103465208826, 3324059753716067662, 2332872368696228714] ++ tail) = some tail from by
      intro tail
      rfl) suffix1197
  | decide +kernel

theorem ok_root_1_0_9_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.r.v).add T4_0.l.v).add T5_9.r.v) T1_5.r T2_9.l T3_1.r T4_0.l T5_9.r suffix1197 = some suffix1198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.r.v).add T4_0.l.v).add T5_9.r.v) T1_5.r T2_9.l T3_1.r T4_0.l T5_9.r ([3314656843055451182] ++ tail) = some tail from by
      intro tail
      rfl) suffix1198
  | decide +kernel

theorem ok_root_1_0_9_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.r.v).add T4_0.r.v).add T5_9.l.v) T1_5.r T2_9.l T3_1.r T4_0.r T5_9.l suffix1198 = some suffix1198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.r.v).add T4_0.r.v).add T5_9.l.v) T1_5.r T2_9.l T3_1.r T4_0.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1198
  | decide +kernel

theorem ok_root_1_0_9_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.r.v).add T4_0.r.v).add T5_9.r.v) T1_5.r T2_9.l T3_1.r T4_0.r T5_9.r suffix1198 = some suffix1198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.r.v).add T4_0.r.v).add T5_9.r.v) T1_5.r T2_9.l T3_1.r T4_0.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1198
  | decide +kernel

theorem ok_root_1_0_9_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.l.v).add T4_0.l.v).add T5_9.l.v) T1_5.r T2_9.r T3_1.l T4_0.l T5_9.l suffix1198 = some suffix1199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.l.v).add T4_0.l.v).add T5_9.l.v) T1_5.r T2_9.r T3_1.l T4_0.l T5_9.l ([8188592368872050] ++ tail) = some tail from by
      intro tail
      rfl) suffix1199
  | decide +kernel

theorem ok_root_1_0_9_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.l.v).add T4_0.l.v).add T5_9.r.v) T1_5.r T2_9.r T3_1.l T4_0.l T5_9.r suffix1199 = some suffix1199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.l.v).add T4_0.l.v).add T5_9.r.v) T1_5.r T2_9.r T3_1.l T4_0.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1199
  | decide +kernel

theorem ok_root_1_0_9_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.l.v).add T4_0.r.v).add T5_9.l.v) T1_5.r T2_9.r T3_1.l T4_0.r T5_9.l suffix1199 = some suffix1199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.l.v).add T4_0.r.v).add T5_9.l.v) T1_5.r T2_9.r T3_1.l T4_0.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1199
  | decide +kernel

theorem ok_root_1_0_9_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.l.v).add T4_0.r.v).add T5_9.r.v) T1_5.r T2_9.r T3_1.l T4_0.r T5_9.r suffix1199 = some suffix1199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.l.v).add T4_0.r.v).add T5_9.r.v) T1_5.r T2_9.r T3_1.l T4_0.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1199
  | decide +kernel

theorem ok_root_1_0_9_b28_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_5.r.l T2_9.r.l T3_1.r.l T4_0.l.l T5_9.l.l suffix1200 = some suffix1201 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_5.r.l T2_9.r.l T3_1.r.l T4_0.l.l T5_9.l.l ([638380845498059418] ++ tail) = some tail from by
      intro tail
      rfl) suffix1201
  | decide +kernel

theorem ok_root_1_0_9_b28_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_5.r.l T2_9.r.l T3_1.r.l T4_0.l.l T5_9.l.r suffix1201 = some suffix1201 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_5.r.l T2_9.r.l T3_1.r.l T4_0.l.l T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1201
  | decide +kernel

theorem ok_root_1_0_9_b28_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_5.r.l T2_9.r.l T3_1.r.l T4_0.l.r T5_9.l.l suffix1201 = some suffix1202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_5.r.l T2_9.r.l T3_1.r.l T4_0.l.r T5_9.l.l ([6997289115625922] ++ tail) = some tail from by
      intro tail
      rfl) suffix1202
  | decide +kernel

theorem ok_root_1_0_9_b28_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_5.r.l T2_9.r.l T3_1.r.l T4_0.l.r T5_9.l.r suffix1202 = some suffix1202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_5.r.l T2_9.r.l T3_1.r.l T4_0.l.r T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1202
  | decide +kernel

theorem ok_root_1_0_9_b28_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_5.r.l T2_9.r.l T3_1.r.r T4_0.l.l T5_9.l.l suffix1202 = some suffix1235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_5.r.l T2_9.r.l T3_1.r.r T4_0.l.l T5_9.l.l ([0, 1371, 1479744735434369594, 1123397415334832234, 1280909052991072570, 1371, 1391, 1371, 1391, 423109663484050114, 854962646410091354, 430845827608758562, 718847505215932898, 1371, 1371, 1371, 1371, 808690359854026078, 1015680149701397942, 528649584787516386, 762748804480330822, 1371, 1391, 1371, 1391, 8355511348186870, 80246451771154430, 7251954356997246, 7111585983950198, 1371, 1371, 1371, 1371] ++ tail) = some tail from by
      intro tail
      rfl) suffix1235
  | decide +kernel

theorem ok_root_1_0_9_b28_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_5.r.l T2_9.r.l T3_1.r.r T4_0.l.l T5_9.l.r suffix1235 = some suffix1252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_5.r.l T2_9.r.l T3_1.r.r T4_0.l.l T5_9.l.r ([0, 3010053815283644730, 2405898564423870530, 5, 1033914761077594722, 2524886931456661874, 1965588138307598514, 2235628193955002762, 2505298322623475158, 1936978844475468830, 2180120447761517726, 512293129174024190, 385229288210288038, 1921395852551864318, 2281358582031065078, 1217559590537293214, 1640739625810300366] ++ tail) = some tail from by
      intro tail
      rfl) suffix1252
  | decide +kernel

theorem ok_root_1_0_9_b28_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_5.r.l T2_9.r.l T3_1.r.r T4_0.l.r T5_9.l.l suffix1252 = some suffix1279 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_5.r.l T2_9.r.l T3_1.r.r T4_0.l.r T5_9.l.l ([0, 1050882424678287314, 1892277101141812594, 1946232335588869826, 1711913213822371178, 448156538853304394, 664188583352764682, 474747128168900546, 1371, 1395, 1181196543574099290, 1280156987944142490, 591224991034329714, 753293004909619962, 644991109922126226, 1414314997772081338, 1504378194138118602, 1333144651681970170, 17, 6583683513830162, 78491932793613258, 6117653994056234, 168150509225159346, 1371, 1395, 617775998614763610, 770836813159778658] ++ tail) = some tail from by
      intro tail
      rfl) suffix1279
  | decide +kernel

theorem ok_root_1_0_9_b28_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_5.r.l T2_9.r.l T3_1.r.r T4_0.l.r T5_9.l.r suffix1279 = some suffix1290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_5.r.l T2_9.r.l T3_1.r.r T4_0.l.r T5_9.l.r ([0, 13, 13, 1631688447311374322, 13, 13, 17, 384622358169840654, 1059313479521241930, 1369947504512216010, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1290
  | decide +kernel

theorem ok_root_1_0_9_b28_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_5.r.l T2_9.r.r T3_1.r.l T4_0.l.l T5_9.l.l suffix1290 = some suffix1291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_5.r.l T2_9.r.r T3_1.r.l T4_0.l.l T5_9.l.l ([8434823518223138] ++ tail) = some tail from by
      intro tail
      rfl) suffix1291
  | decide +kernel

theorem ok_root_1_0_9_b28_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_5.r.l T2_9.r.r T3_1.r.l T4_0.l.l T5_9.l.r suffix1291 = some suffix1291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_5.r.l T2_9.r.r T3_1.r.l T4_0.l.l T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1291
  | decide +kernel

theorem ok_root_1_0_9_b28_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_5.r.l T2_9.r.r T3_1.r.l T4_0.l.r T5_9.l.l suffix1291 = some suffix1292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_5.r.l T2_9.r.r T3_1.r.l T4_0.l.r T5_9.l.l ([7524187809466834] ++ tail) = some tail from by
      intro tail
      rfl) suffix1292
  | decide +kernel

theorem ok_root_1_0_9_b28_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_5.r.l T2_9.r.r T3_1.r.l T4_0.l.r T5_9.l.r suffix1292 = some suffix1292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_5.r.l T2_9.r.r T3_1.r.l T4_0.l.r T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1292
  | decide +kernel

theorem ok_root_1_0_9_b28_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_5.r.l T2_9.r.r T3_1.r.r T4_0.l.l T5_9.l.l suffix1292 = some suffix1322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_5.r.l T2_9.r.r T3_1.r.r T4_0.l.l T5_9.l.l ([0, 702498828745448082, 5, 8461392512883178, 8391435850316522, 1371, 2075348532167973106, 1371, 1371, 5, 8962134562249322, 5, 1832663656098175178, 1089667076102035482, 1291942288653555938, 27020061424885334, 8970937831792478, 7976958345825358, 7884921281703182, 1371, 1371, 1371, 1371, 387307491086048558, 8460262861499478, 8398990690057454, 1346573370422213618, 1373454651411668110, 270213712408189982, 126090269144653198] ++ tail) = some tail from by
      intro tail
      rfl) suffix1322
  | decide +kernel

theorem ok_root_1_0_9_b28_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_5.r.l T2_9.r.r T3_1.r.r T4_0.l.l T5_9.l.r suffix1322 = some suffix1330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_5.r.l T2_9.r.r T3_1.r.r T4_0.l.l T5_9.l.r ([0, 5, 1606416696891939122, 7841335697407494, 1679049321921650070, 187994348875423734, 971136873114115902, 638973178667867494] ++ tail) = some tail from by
      intro tail
      rfl) suffix1330
  | decide +kernel

theorem ok_root_1_0_9_b28_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_5.r.l T2_9.r.r T3_1.r.r T4_0.l.r T5_9.l.l suffix1330 = some suffix1363 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_5.r.l T2_9.r.r T3_1.r.r T4_0.l.r T5_9.l.l ([0, 7639103895357674, 7525055149009346, 21, 42990902290663682, 1371, 1395, 448033394482070898, 673019861560698586, 8170700897507690, 8109402973035034, 21, 21, 8689765759293178, 170520619882911818, 7718089300076114, 7524892879615866, 7321920150137618, 7216615974054842, 21, 21, 1371, 1371, 1375, 6135186536679962, 21, 21, 21, 21, 1371, 7849364203621258, 1387, 7128406699051594] ++ tail) = some tail from by
      intro tail
      rfl) suffix1363
  | decide +kernel

theorem ok_root_1_0_9_b28_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_5.r.l T2_9.r.r T3_1.r.r T4_0.l.r T5_9.l.r suffix1363 = some suffix1382 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_5.r.l T2_9.r.r T3_1.r.r T4_0.l.r T5_9.l.r ([0, 376617914319530554, 1069750044947413114, 1425323309100841266, 925045518639917018, 665485612958095658, 259489140482832498, 7111363303984246, 6627655665429370, 186727857888160918, 708934308304563414, 276175328049851090, 636313764523707210, 7708991233969222, 21, 7735422797782166, 7639206679830006, 6970386085939994, 6786071657794582] ++ tail) = some tail from by
      intro tail
      rfl) suffix1382
  | decide +kernel

theorem ok_root_1_0_9_b28_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_5.r.r T2_9.r.l T3_1.r.l T4_0.l.l T5_9.l.l suffix1382 = some suffix1383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_5.r.r T2_9.r.l T3_1.r.l T4_0.l.l T5_9.l.l ([484984893867298190] ++ tail) = some tail from by
      intro tail
      rfl) suffix1383
  | decide +kernel

theorem ok_root_1_0_9_b28_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_5.r.r T2_9.r.l T3_1.r.l T4_0.l.l T5_9.l.r suffix1383 = some suffix1383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_5.r.r T2_9.r.l T3_1.r.l T4_0.l.l T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1383
  | decide +kernel

theorem ok_root_1_0_9_b28_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_5.r.r T2_9.r.l T3_1.r.l T4_0.l.r T5_9.l.l suffix1383 = some suffix1384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_5.r.r T2_9.r.l T3_1.r.l T4_0.l.r T5_9.l.l ([6838220275510286] ++ tail) = some tail from by
      intro tail
      rfl) suffix1384
  | decide +kernel

theorem ok_root_1_0_9_b28_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_5.r.r T2_9.r.l T3_1.r.l T4_0.l.r T5_9.l.r suffix1384 = some suffix1384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_5.r.r T2_9.r.l T3_1.r.l T4_0.l.r T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1384
  | decide +kernel

theorem ok_root_1_0_9_b28_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_5.r.r T2_9.r.l T3_1.r.r T4_0.l.l T5_9.l.l suffix1384 = some suffix1413 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_5.r.r T2_9.r.l T3_1.r.r T4_0.l.l T5_9.l.l ([0, 9, 9, 456503410950315574, 9, 1379, 2019172230183481046, 1405711352533335550, 1459728383120662126, 341018487946366974, 502972453260038142, 7022645642661542, 6899809376505678, 1371, 1524857701348143102, 1371, 1379, 9, 9, 9, 1442108833839996718, 9, 9, 114976601106579454, 1, 1542809676854079486, 1542669351632048126, 943101597950754814, 988023605750235134] ++ tail) = some tail from by
      intro tail
      rfl) suffix1413
  | decide +kernel

theorem ok_root_1_0_9_b28_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_5.r.r T2_9.r.l T3_1.r.r T4_0.l.l T5_9.l.r suffix1413 = some suffix1421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_5.r.r T2_9.r.l T3_1.r.r T4_0.l.l T5_9.l.r ([0, 2118146109387280118, 1621814126679547558, 1686785347110572030, 1005810289295732734, 1316418097852411902, 9, 1123026299102580734] ++ tail) = some tail from by
      intro tail
      rfl) suffix1421
  | decide +kernel

theorem ok_root_1_0_9_b28_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_5.r.r T2_9.r.l T3_1.r.r T4_0.l.r T5_9.l.l suffix1421 = some suffix1443 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_5.r.r T2_9.r.l T3_1.r.r T4_0.l.r T5_9.l.l ([0, 59496769041055118, 275660755095117238, 1112397436388604974, 1179951533836147918, 1139419120597244546, 17, 6442438871649542, 6328321431104926, 21, 21, 5312269508165158, 5083957384765262, 4802551815781382, 148865074893339838, 1148777368291114470, 1040453778840485598, 6371674680442518, 257680110851686398, 383737186223833086, 221212063668633062, 76850919760723694] ++ tail) = some tail from by
      intro tail
      rfl) suffix1443
  | decide +kernel

theorem ok_root_1_0_9_b28_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_5.r.r T2_9.r.l T3_1.r.r T4_0.l.r T5_9.l.r suffix1443 = some suffix1444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_5.r.r T2_9.r.l T3_1.r.r T4_0.l.r T5_9.l.r ([1423145501950062270] ++ tail) = some tail from by
      intro tail
      rfl) suffix1444
  | decide +kernel

theorem ok_root_1_0_9_b28_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_5.r.r T2_9.r.r T3_1.r.l T4_0.l.l T5_9.l.l suffix1444 = some suffix1445 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_5.r.r T2_9.r.r T3_1.r.l T4_0.l.l T5_9.l.l ([8011773107842294] ++ tail) = some tail from by
      intro tail
      rfl) suffix1445
  | decide +kernel

theorem ok_root_1_0_9_b28_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_5.r.r T2_9.r.r T3_1.r.l T4_0.l.l T5_9.l.r suffix1445 = some suffix1445 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_5.r.r T2_9.r.r T3_1.r.l T4_0.l.l T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1445
  | decide +kernel

theorem ok_root_1_0_9_b28_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_5.r.r T2_9.r.r T3_1.r.l T4_0.l.r T5_9.l.l suffix1445 = some suffix1446 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_5.r.r T2_9.r.r T3_1.r.l T4_0.l.r T5_9.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1446
  | decide +kernel

theorem ok_root_1_0_9_b28_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_5.r.r T2_9.r.r T3_1.r.l T4_0.l.r T5_9.l.r suffix1446 = some suffix1446 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_5.r.r T2_9.r.r T3_1.r.l T4_0.l.r T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1446
  | decide +kernel

theorem ok_root_1_0_9_b28_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_5.r.r T2_9.r.r T3_1.r.r T4_0.l.l T5_9.l.l suffix1446 = some suffix1471 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_5.r.r T2_9.r.r T3_1.r.r T4_0.l.l T5_9.l.l ([0, 89542114661691390, 1, 7690621080899086, 7594155943308950, 1371, 1165558794085994494, 1371, 1371, 8951915829366710, 8134429102476734, 1, 945752328723414846, 900628839444127742, 8617278184017758, 26429890304872446, 7505516241121150, 1255317765039034366, 1, 610749538724704254, 664626029300051966, 1, 1035243563981197310, 350283609806123006, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1471
  | decide +kernel

theorem ok_root_1_0_9_b28_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_5.r.r T2_9.r.r T3_1.r.r T4_0.l.l T5_9.l.r suffix1471 = some suffix1476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_5.r.r T2_9.r.r T3_1.r.r T4_0.l.l T5_9.l.r ([0, 1, 601664480234622974, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1476
  | decide +kernel

theorem ok_root_1_0_9_b28_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_5.r.r T2_9.r.r T3_1.r.r T4_0.l.r T5_9.l.l suffix1476 = some suffix1507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_5.r.r T2_9.r.r T3_1.r.r T4_0.l.r T5_9.l.l ([0, 21, 7031485402230046, 21, 21, 1371, 6582768711011878, 6178281979124650, 6011413741841518, 21, 21, 21, 21, 1371, 7488174139780502, 21, 21, 21, 21, 21, 6599450125623182, 6450285751877630, 21, 5958185876962846, 21, 21, 21, 7399448487980750, 7267859128823582, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1507
  | decide +kernel

theorem ok_root_1_0_9_b28_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_5.r.r T2_9.r.r T3_1.r.r T4_0.l.r T5_9.l.r suffix1507 = some suffix1521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_5.r.r T2_9.r.r T3_1.r.r T4_0.l.r T5_9.l.r ([0, 6934968716684726, 6363248364728118, 204293242552979454, 5800599357271366, 5488715739385446, 7356567541968486, 1, 6758772662004934, 6591947349200286, 204476985566400510, 5782517247549118, 1, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1521
  | decide +kernel

theorem ok_root_1_0_9_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.r.v).add T4_0.l.v).add T5_9.l.v) T1_5.r T2_9.r T3_1.r T4_0.l T5_9.l suffix1199 = some suffix1521 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_5.r T2_9.r T3_1.r T4_0.l T5_9.l suffix1200 = some suffix1521
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1382)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1290)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1202)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1201)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1201)
            · exact ok_root_1_0_9_b28_b0
            · exact ok_root_1_0_9_b28_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1202)
            · exact ok_root_1_0_9_b28_b2
            · exact ok_root_1_0_9_b28_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1252)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1235)
            · exact ok_root_1_0_9_b28_b4
            · exact ok_root_1_0_9_b28_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1279)
            · exact ok_root_1_0_9_b28_b6
            · exact ok_root_1_0_9_b28_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1292)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1291)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1291)
            · exact ok_root_1_0_9_b28_b8
            · exact ok_root_1_0_9_b28_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1292)
            · exact ok_root_1_0_9_b28_b10
            · exact ok_root_1_0_9_b28_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1330)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1322)
            · exact ok_root_1_0_9_b28_b12
            · exact ok_root_1_0_9_b28_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1363)
            · exact ok_root_1_0_9_b28_b14
            · exact ok_root_1_0_9_b28_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1444)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1384)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1383)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1383)
            · exact ok_root_1_0_9_b28_b16
            · exact ok_root_1_0_9_b28_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1384)
            · exact ok_root_1_0_9_b28_b18
            · exact ok_root_1_0_9_b28_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1421)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1413)
            · exact ok_root_1_0_9_b28_b20
            · exact ok_root_1_0_9_b28_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1443)
            · exact ok_root_1_0_9_b28_b22
            · exact ok_root_1_0_9_b28_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1446)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1445)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1445)
            · exact ok_root_1_0_9_b28_b24
            · exact ok_root_1_0_9_b28_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1446)
            · exact ok_root_1_0_9_b28_b26
            · exact ok_root_1_0_9_b28_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1476)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1471)
            · exact ok_root_1_0_9_b28_b28
            · exact ok_root_1_0_9_b28_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1507)
            · exact ok_root_1_0_9_b28_b30
            · exact ok_root_1_0_9_b28_b31

theorem ok_root_1_0_9_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.r.v).add T4_0.l.v).add T5_9.r.v) T1_5.r T2_9.r T3_1.r T4_0.l T5_9.r suffix1521 = some suffix1522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.r.v).add T4_0.l.v).add T5_9.r.v) T1_5.r T2_9.r T3_1.r T4_0.l T5_9.r ([2324041393267916798] ++ tail) = some tail from by
      intro tail
      rfl) suffix1522
  | decide +kernel

theorem ok_root_1_0_9_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.r.v).add T4_0.r.v).add T5_9.l.v) T1_5.r T2_9.r T3_1.r T4_0.r T5_9.l suffix1522 = some suffix1534 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.r.v).add T4_0.r.v).add T5_9.l.v) T1_5.r T2_9.r T3_1.r T4_0.r T5_9.l ([0, 401453683758212994, 17, 21, 6503867535894570, 5712854818679322, 21, 4696527238478738, 21, 6336101449747106, 5650448474827870, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1534
  | decide +kernel

theorem ok_root_1_0_9_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.r.v).add T4_0.r.v).add T5_9.r.v) T1_5.r T2_9.r T3_1.r T4_0.r T5_9.r suffix1534 = some suffix1535 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.r.v).add T4_0.r.v).add T5_9.r.v) T1_5.r T2_9.r T3_1.r T4_0.r T5_9.r ([1347376730341010438] ++ tail) = some tail from by
      intro tail
      rfl) suffix1535
  | decide +kernel

theorem ok_root_1_0_9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_5.v).add T2_9.v).add T3_1.v).add T4_0.v).add T5_9.v) T1_5 T2_9 T3_1 T4_0 T5_9 suffix1061 = some suffix1535 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_5 T2_9 T3_1 T4_0 T5_9 suffix1062 = some suffix1535
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1165)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1079)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1062)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1062)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1062)
            · exact ok_root_1_0_9_b0
            · exact ok_root_1_0_9_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1062)
            · exact ok_root_1_0_9_b2
            · exact ok_root_1_0_9_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1079)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1079)
            · exact ok_root_1_0_9_b4
            · exact ok_root_1_0_9_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1079)
            · exact ok_root_1_0_9_b6
            · exact ok_root_1_0_9_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1080)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1080)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1080)
            · exact ok_root_1_0_9_b8
            · exact ok_root_1_0_9_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1080)
            · exact ok_root_1_0_9_b10
            · exact ok_root_1_0_9_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1161)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1160)
            · exact ok_root_1_0_9_b12
            · exact ok_root_1_0_9_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1165)
            · exact ok_root_1_0_9_b14
            · exact ok_root_1_0_9_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1198)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1165)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1165)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1165)
            · exact ok_root_1_0_9_b16
            · exact ok_root_1_0_9_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1165)
            · exact ok_root_1_0_9_b18
            · exact ok_root_1_0_9_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1198)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1197)
            · exact ok_root_1_0_9_b20
            · exact ok_root_1_0_9_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1198)
            · exact ok_root_1_0_9_b22
            · exact ok_root_1_0_9_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1199)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1199)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1199)
            · exact ok_root_1_0_9_b24
            · exact ok_root_1_0_9_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1199)
            · exact ok_root_1_0_9_b26
            · exact ok_root_1_0_9_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1522)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1521)
            · exact ok_root_1_0_9_b28
            · exact ok_root_1_0_9_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1534)
            · exact ok_root_1_0_9_b30
            · exact ok_root_1_0_9_b31


end MUB6Joint.Seed0Native.Slab05_09
