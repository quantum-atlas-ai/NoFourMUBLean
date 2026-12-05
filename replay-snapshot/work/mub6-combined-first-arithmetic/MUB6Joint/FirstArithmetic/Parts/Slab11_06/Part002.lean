import MUB6Joint.FirstArithmetic.Parts.Slab11_06.Part001

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab11_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_11_3_11_b27_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.r.v).add T3_11.l.r.v).add T4_3.r.l.v).add T5_11.r.l.v) T1_11.r.r T2_6.r.r T3_11.l.r T4_3.r.l T5_11.r.l suffix1304 = some suffix1305 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.r.v).add T3_11.l.r.v).add T4_3.r.l.v).add T5_11.r.l.v) T1_11.r.r T2_6.r.r T3_11.l.r T4_3.r.l T5_11.r.l ([2377909354290555770] ++ tail) = some tail from by
      intro tail
      rfl) suffix1305
  | decide +kernel

theorem ok_root_11_3_11_b27_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.r.v).add T3_11.l.r.v).add T4_3.r.l.v).add T5_11.r.r.v) T1_11.r.r T2_6.r.r T3_11.l.r T4_3.r.l T5_11.r.r suffix1305 = some suffix1306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.r.v).add T3_11.l.r.v).add T4_3.r.l.v).add T5_11.r.r.v) T1_11.r.r T2_6.r.r T3_11.l.r T4_3.r.l T5_11.r.r ([2586538490330094854] ++ tail) = some tail from by
      intro tail
      rfl) suffix1306
  | decide +kernel

theorem ok_root_11_3_11_b27_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.r.v).add T3_11.l.r.v).add T4_3.r.r.v).add T5_11.r.l.v) T1_11.r.r T2_6.r.r T3_11.l.r T4_3.r.r T5_11.r.l suffix1306 = some suffix1313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.r.v).add T3_11.l.r.v).add T4_3.r.r.v).add T5_11.r.l.v) T1_11.r.r T2_6.r.r T3_11.l.r T4_3.r.r T5_11.r.l ([0, 3215578207316804882, 2639117582823376394, 2945362649935619634, 4121302478453178374, 2918340518925035578, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1313
  | decide +kernel

theorem ok_root_11_3_11_b27_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.r.v).add T3_11.l.r.v).add T4_3.r.r.v).add T5_11.r.r.v) T1_11.r.r T2_6.r.r T3_11.l.r T4_3.r.r T5_11.r.r suffix1313 = some suffix1333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.r.v).add T3_11.l.r.v).add T4_3.r.r.v).add T5_11.r.r.v) T1_11.r.r T2_6.r.r T3_11.l.r T4_3.r.r T5_11.r.r ([0, 5, 5, 3922642871929059450, 5, 3190249406351808522, 5, 4609225203540078798, 5, 3787535367499700930, 3290084022201359082, 4608270895265940294, 4609963172768691562, 5, 5, 5, 4609182328282044754, 5, 21, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1333
  | decide +kernel

theorem ok_root_11_3_11_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_11.l.v).add T4_3.r.v).add T5_11.r.v) T1_11.r T2_6.r T3_11.l T4_3.r T5_11.r suffix1061 = some suffix1333 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_11.r T2_6.r T3_11.l T4_3.r T5_11.r suffix1062 = some suffix1333
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1267)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1070)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1066)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1064)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1063)
            · exact ok_root_11_3_11_b27_b0
            · exact ok_root_11_3_11_b27_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1065)
            · exact ok_root_11_3_11_b27_b2
            · exact ok_root_11_3_11_b27_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1068)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1067)
            · exact ok_root_11_3_11_b27_b4
            · exact ok_root_11_3_11_b27_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1069)
            · exact ok_root_11_3_11_b27_b6
            · exact ok_root_11_3_11_b27_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1179)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1127)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1101)
            · exact ok_root_11_3_11_b27_b8
            · exact ok_root_11_3_11_b27_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1156)
            · exact ok_root_11_3_11_b27_b10
            · exact ok_root_11_3_11_b27_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1230)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1197)
            · exact ok_root_11_3_11_b27_b12
            · exact ok_root_11_3_11_b27_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1241)
            · exact ok_root_11_3_11_b27_b14
            · exact ok_root_11_3_11_b27_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1274)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1271)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1269)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1268)
            · exact ok_root_11_3_11_b27_b16
            · exact ok_root_11_3_11_b27_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1270)
            · exact ok_root_11_3_11_b27_b18
            · exact ok_root_11_3_11_b27_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1273)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1272)
            · exact ok_root_11_3_11_b27_b20
            · exact ok_root_11_3_11_b27_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1273)
            · exact ok_root_11_3_11_b27_b22
            · exact ok_root_11_3_11_b27_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1304)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1280)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1279)
            · exact ok_root_11_3_11_b27_b24
            · exact ok_root_11_3_11_b27_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1294)
            · exact ok_root_11_3_11_b27_b26
            · exact ok_root_11_3_11_b27_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1306)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1305)
            · exact ok_root_11_3_11_b27_b28
            · exact ok_root_11_3_11_b27_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1313)
            · exact ok_root_11_3_11_b27_b30
            · exact ok_root_11_3_11_b27_b31

theorem ok_root_11_3_11_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_11.r.v).add T4_3.l.v).add T5_11.l.v) T1_11.r T2_6.r T3_11.r T4_3.l T5_11.l suffix1333 = some suffix1333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_11.r.v).add T4_3.l.v).add T5_11.l.v) T1_11.r T2_6.r T3_11.r T4_3.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1333
  | decide +kernel

theorem ok_root_11_3_11_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_11.r.v).add T4_3.l.v).add T5_11.r.v) T1_11.r T2_6.r T3_11.r T4_3.l T5_11.r suffix1333 = some suffix1337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_11.r.v).add T4_3.l.v).add T5_11.r.v) T1_11.r T2_6.r T3_11.r T4_3.l T5_11.r ([0, 1, 1, 2369912635489279998] ++ tail) = some tail from by
      intro tail
      rfl) suffix1337
  | decide +kernel

theorem ok_root_11_3_11_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_11.r.v).add T4_3.r.v).add T5_11.l.v) T1_11.r T2_6.r T3_11.r T4_3.r T5_11.l suffix1337 = some suffix1337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_11.r.v).add T4_3.r.v).add T5_11.l.v) T1_11.r T2_6.r T3_11.r T4_3.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1337
  | decide +kernel

theorem ok_root_11_3_11_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_11.r.v).add T4_3.r.v).add T5_11.r.v) T1_11.r T2_6.r T3_11.r T4_3.r T5_11.r suffix1337 = some suffix1358 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_11.r.v).add T4_3.r.v).add T5_11.r.v) T1_11.r T2_6.r T3_11.r T4_3.r T5_11.r ([0, 2197764068466904358, 17, 2098684884927516342, 17, 0, 17, 2098684266956172462, 17, 17, 17, 17, 2891317758011911814, 17, 4607337371923015634, 17, 17, 17, 3008412224261144342, 3117149370676961278, 4607541153351736790] ++ tail) = some tail from by
      intro tail
      rfl) suffix1358
  | decide +kernel

theorem ok_root_11_3_11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_6.v).add T3_11.v).add T4_3.v).add T5_11.v) T1_11 T2_6 T3_11 T4_3 T5_11 suffix979 = some suffix1358 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_11 T2_6 T3_11 T4_3 T5_11 suffix980 = some suffix1358
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1033)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix984)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix983)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix982)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix981)
            · exact ok_root_11_3_11_b0
            · exact ok_root_11_3_11_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix982)
            · exact ok_root_11_3_11_b2
            · exact ok_root_11_3_11_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix984)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix983)
            · exact ok_root_11_3_11_b4
            · exact ok_root_11_3_11_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix984)
            · exact ok_root_11_3_11_b6
            · exact ok_root_11_3_11_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1027)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1002)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix985)
            · exact ok_root_11_3_11_b8
            · exact ok_root_11_3_11_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1007)
            · exact ok_root_11_3_11_b10
            · exact ok_root_11_3_11_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1028)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1027)
            · exact ok_root_11_3_11_b12
            · exact ok_root_11_3_11_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1028)
            · exact ok_root_11_3_11_b14
            · exact ok_root_11_3_11_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1038)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1036)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1035)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1034)
            · exact ok_root_11_3_11_b16
            · exact ok_root_11_3_11_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1035)
            · exact ok_root_11_3_11_b18
            · exact ok_root_11_3_11_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1037)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1036)
            · exact ok_root_11_3_11_b20
            · exact ok_root_11_3_11_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1037)
            · exact ok_root_11_3_11_b22
            · exact ok_root_11_3_11_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1333)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1053)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1041)
            · exact ok_root_11_3_11_b24
            · exact ok_root_11_3_11_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1061)
            · exact ok_root_11_3_11_b26
            · exact ok_root_11_3_11_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1337)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1333)
            · exact ok_root_11_3_11_b28
            · exact ok_root_11_3_11_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1337)
            · exact ok_root_11_3_11_b30
            · exact ok_root_11_3_11_b31

theorem ok_root_11_3 : run_root_11 T4_3 suffix915 = some suffix1358 := by
  have h12 : allH [] run_root_11_3 suffix1358 = some suffix1358 := rfl
  have h11 := prepend (f := run_root_11_3) ok_root_11_3_11 h12
  have h10 := prepend (f := run_root_11_3) ok_root_11_3_10 h11
  have h9 := prepend (f := run_root_11_3) ok_root_11_3_9 h10
  have h8 := prepend (f := run_root_11_3) ok_root_11_3_8 h9
  have h7 := prepend (f := run_root_11_3) ok_root_11_3_7 h8
  have h6 := prepend (f := run_root_11_3) ok_root_11_3_6 h7
  have h5 := prepend (f := run_root_11_3) ok_root_11_3_5 h6
  have h4 := prepend (f := run_root_11_3) ok_root_11_3_4 h5
  have h3 := prepend (f := run_root_11_3) ok_root_11_3_3 h4
  have h2 := prepend (f := run_root_11_3) ok_root_11_3_2 h3
  have h1 := prepend (f := run_root_11_3) ok_root_11_3_1 h2
  have h0 := prepend (f := run_root_11_3) ok_root_11_3_0 h1
  exact h0

theorem ok_root_11_4 : run_root_11 T4_4 suffix1358 = some suffix1381 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_4 ([0, 0, 4069160996416002314, 4205114104764962674, 0, 4194619275128908714, 4610059263107709338, 0, 0, 1909534007195394902, 2485995300010295854, 0, 2540407545661759510, 2883898392676770486, 2846282449861149706, 3652891937470801090, 3226251695199371270, 4051544470683029510, 4130345042434891782, 4609330627148911382, 0, 3769518904286677234, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1381
  | decide +kernel

theorem ok_root_11_5 : run_root_11 T4_5 suffix1381 = some suffix1381 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1381
  | decide +kernel

theorem ok_root_11_6 : run_root_11 T4_6 suffix1381 = some suffix1381 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1381
  | decide +kernel

theorem ok_root_11_7 : run_root_11 T4_7 suffix1381 = some suffix1383 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_7 ([2405158981224484870, 2621102433659380978] ++ tail) = some tail from by
      intro tail
      rfl) suffix1383
  | decide +kernel

theorem ok_root_11_8 : run_root_11 T4_8 suffix1383 = some suffix1384 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_8 ([2891317947578934994] ++ tail) = some tail from by
      intro tail
      rfl) suffix1384
  | decide +kernel

theorem ok_root_11_9 : run_root_11 T4_9 suffix1384 = some suffix1384 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1384
  | decide +kernel

theorem ok_root_11_10 : run_root_11 T4_10 suffix1384 = some suffix1384 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1384
  | decide +kernel

theorem ok_root_11_11 : run_root_11 T4_11 suffix1384 = some suffix1386 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_11 ([1004812287695339518, 446994360673550334] ++ tail) = some tail from by
      intro tail
      rfl) suffix1386
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix906 = some suffix1386 := by
  have h12 : allH [] run_root_11 suffix1386 = some suffix1386 := rfl
  have h11 := prepend (f := run_root_11) ok_root_11_11 h12
  have h10 := prepend (f := run_root_11) ok_root_11_10 h11
  have h9 := prepend (f := run_root_11) ok_root_11_9 h10
  have h8 := prepend (f := run_root_11) ok_root_11_8 h9
  have h7 := prepend (f := run_root_11) ok_root_11_7 h8
  have h6 := prepend (f := run_root_11) ok_root_11_6 h7
  have h5 := prepend (f := run_root_11) ok_root_11_5 h6
  have h4 := prepend (f := run_root_11) ok_root_11_4 h5
  have h3 := prepend (f := run_root_11) ok_root_11_3 h4
  have h2 := prepend (f := run_root_11) ok_root_11_2 h3
  have h1 := prepend (f := run_root_11) ok_root_11_1 h2
  have h0 := prepend (f := run_root_11) ok_root_11_0 h1
  exact h0

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_11.v).add T2_6.v) T1_11 T2_6 L3 L4 L5 suffix0 = some suffix1386 := by
  have h12 : allH [] run_root suffix1386 = some suffix1386 := rfl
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


end MUB6Joint.Seed0Native.Slab11_06
