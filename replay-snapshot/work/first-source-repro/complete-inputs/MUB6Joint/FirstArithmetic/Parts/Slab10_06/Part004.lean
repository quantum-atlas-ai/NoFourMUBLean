import MUB6Joint.FirstArithmetic.Parts.Slab10_06.Part003

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab10_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_7_9_0_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.r.v).add T4_9.l.v).add T5_0.r.v) T1_10.r T2_6.l T3_7.r T4_9.l T5_0.r suffix2975 = some suffix2975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.r.v).add T4_9.l.v).add T5_0.r.v) T1_10.r T2_6.l T3_7.r T4_9.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2975
  | decide +kernel

theorem ok_root_7_9_0_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.r.v).add T4_9.r.v).add T5_0.l.v) T1_10.r T2_6.l T3_7.r T4_9.r T5_0.l suffix2975 = some suffix2975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.r.v).add T4_9.r.v).add T5_0.l.v) T1_10.r T2_6.l T3_7.r T4_9.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2975
  | decide +kernel

theorem ok_root_7_9_0_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.r.v).add T4_9.r.v).add T5_0.r.v) T1_10.r T2_6.l T3_7.r T4_9.r T5_0.r suffix2975 = some suffix2975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.r.v).add T4_9.r.v).add T5_0.r.v) T1_10.r T2_6.l T3_7.r T4_9.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2975
  | decide +kernel

theorem ok_root_7_9_0_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.l.v).add T4_9.l.v).add T5_0.l.v) T1_10.r T2_6.r T3_7.l T4_9.l T5_0.l suffix2975 = some suffix3197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.l.v).add T4_9.l.v).add T5_0.l.v) T1_10.r T2_6.r T3_7.l T4_9.l T5_0.l ([0, 3208501879312105478, 3182720684358898462, 2315989301857055630, 2362423437814666922, 0, 3770887847559782406, 3843156556478586886, 2651, 3970410028779671558, 3071744323530719238, 3396548690991202310, 2655, 3407126731029483542, 2651, 4491027659839070214, 2651, 2651, 2651, 3859591756637421838, 2651, 2655, 3852102242700492806, 3961279752305246214, 1, 3491045091838271494, 3608472843490107398, 3501464750449057798, 3654692390466154502, 4454990280804847622, 4365177833340428294, 4609472024251981942, 4582485585559461894, 2659, 4130115802989436934, 2659, 2659, 3915895770931081222, 0, 3692704747850043966, 3863533439034593694, 3129904070014277034, 3318800013479384282, 2453493597312390610, 2822639027285398738, 2354774787122796458, 5, 2651, 4611183044458803798, 3485784711639668474, 3846072639281968530, 2659, 2655, 2571220011330836738, 2886225523292247986, 4187951318901985286, 4160612770364510214, 3566850222401467342, 3201285164361585326, 3453284107390292486, 13, 3012300435764548906, 4611068994933400046, 4610840159839031598, 3746800104620406130, 4188346433931645894, 2659, 4277600927709401558, 3156987403009267490, 3372852073421870570, 4375891869406598258, 0, 1792836378616866010, 2315473863486858110, 1262806696338781714, 2046617465886086290, 1031859965806593938, 231227235187751226, 1060100492325033866, 2659, 2531030219010122954, 2659, 2655, 1130446056709032114, 1621523176995243874, 212627278017682186, 1032506650441267466, 2594081571369689558, 3098625587575152646, 2280453085720171310, 2848064968669327718, 1630320030226670906, 2098931903164343286, 1172250918566598298, 1757894792093873402, 2659, 3125505498194207454, 2659, 2659, 1837476064929375962, 2215778536900371834, 2659, 1730032935862122018, 4508111155453104950, 0, 1543322313414416442, 5, 5, 826959753576978938, 2659, 2655, 1742073994288306818, 5, 475520549922020346, 1254660637124991506, 1070707891356310426, 2101804237783569930, 2516073556190696714, 13, 5, 1263756441286613090, 5, 5, 2659, 2659, 2165570980506769714, 2525674009807296490, 988834579563420242, 1722964938638497898, 1408544057092741802, 5, 3362028100387870602, 3244398717228015622, 13, 2901215360299925998, 13, 0, 1, 3698465670676529158, 1, 3753604438650658822, 3789729812572471302, 4365160412424962054, 1, 4573408223056805894, 21, 4184132747002998790, 4139483744613097478, 4383615435478925318, 4302752776676335622, 1, 4211497477908500486, 1, 4374704945776492550, 21, 4338332930655592454, 4250047818360799238, 4609921462932312398, 0, 3314719075240091654, 3459300284388360198, 3172033869986873510, 3451476726063779846, 2413937525843444582, 2801247283018817974, 13, 2577374001979134622, 3269620719971803854, 3634412393115230502, 2659, 3959683885232021510, 2458972864643663162, 2783232132496319470, 2659, 2801564423168271038, 3616838258344337414, 1, 13, 13, 13, 3368700801288634422, 13, 13, 3742498826522444094, 3985798811265785862, 4139678353003438086, 4104014310737379334, 2972383281962255326, 3251606562126979734, 3260623720919654918, 3706717578884390950, 4382010734382571894, 0, 13, 13, 13, 13, 13, 13, 13, 5, 2659, 3781550338734035478, 2805284832211375954, 3057257412869232154, 2659, 2443427001910957538, 13, 2291214442525890562, 13, 13, 13, 13, 13, 4366798327393226758, 13, 13, 13, 13, 13, 13, 3969662974884320482] ++ tail) = some tail from by
      intro tail
      rfl) suffix3197
  | decide +kernel

theorem ok_root_7_9_0_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.l.v).add T4_9.l.v).add T5_0.r.v) T1_10.r T2_6.r T3_7.l T4_9.l T5_0.r suffix3197 = some suffix3198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.l.v).add T4_9.l.v).add T5_0.r.v) T1_10.r T2_6.r T3_7.l T4_9.l T5_0.r ([4608987879899960714] ++ tail) = some tail from by
      intro tail
      rfl) suffix3198
  | decide +kernel

theorem ok_root_7_9_0_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.l.v).add T4_9.r.v).add T5_0.l.v) T1_10.r T2_6.r T3_7.l T4_9.r T5_0.l suffix3198 = some suffix3205 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.l.v).add T4_9.r.v).add T5_0.l.v) T1_10.r T2_6.r T3_7.l T4_9.r T5_0.l ([0, 3354283284761680154, 3637706184544229306, 2624185660302432882, 3764155556361893634, 3065442288940357938, 3389577759171811298] ++ tail) = some tail from by
      intro tail
      rfl) suffix3205
  | decide +kernel

theorem ok_root_7_9_0_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.l.v).add T4_9.r.v).add T5_0.r.v) T1_10.r T2_6.r T3_7.l T4_9.r T5_0.r suffix3205 = some suffix3206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.l.v).add T4_9.r.v).add T5_0.r.v) T1_10.r T2_6.r T3_7.l T4_9.r T5_0.r ([3924880918384220394] ++ tail) = some tail from by
      intro tail
      rfl) suffix3206
  | decide +kernel

theorem ok_root_7_9_0_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.r.v).add T4_9.l.v).add T5_0.l.v) T1_10.r T2_6.r T3_7.r T4_9.l T5_0.l suffix3206 = some suffix3248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.r.v).add T4_9.l.v).add T5_0.l.v) T1_10.r T2_6.r T3_7.r T4_9.l T5_0.l ([0, 1406002692501542666, 1414138760803854634, 2819261647309510546, 1470051030623329058, 5, 2270315588529366322, 13, 0, 17, 17, 13, 13, 13, 17, 17, 995304227604940850, 1567446184351413842, 17, 17, 17, 851602249977141450, 13, 13, 13, 13, 13, 13, 17, 17, 2125707587358639514, 2585074981630518190, 17, 17, 17, 1702369317537220210, 3260614367079671202, 2298106843522029818, 3127094055125653418, 1720383388924946602, 2476988100737320906, 1505240213159852682] ++ tail) = some tail from by
      intro tail
      rfl) suffix3248
  | decide +kernel

theorem ok_root_7_9_0_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.r.v).add T4_9.l.v).add T5_0.r.v) T1_10.r T2_6.r T3_7.r T4_9.l T5_0.r suffix3248 = some suffix3249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.r.v).add T4_9.l.v).add T5_0.r.v) T1_10.r T2_6.r T3_7.r T4_9.l T5_0.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3249
  | decide +kernel

theorem ok_root_7_9_0_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.r.v).add T4_9.r.v).add T5_0.l.v) T1_10.r T2_6.r T3_7.r T4_9.r T5_0.l suffix3249 = some suffix3250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.r.v).add T4_9.r.v).add T5_0.l.v) T1_10.r T2_6.r T3_7.r T4_9.r T5_0.l ([1723096755127458234] ++ tail) = some tail from by
      intro tail
      rfl) suffix3250
  | decide +kernel

theorem ok_root_7_9_0_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.r.v).add T4_9.r.v).add T5_0.r.v) T1_10.r T2_6.r T3_7.r T4_9.r T5_0.r suffix3250 = some suffix3250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.r.v).add T4_9.r.v).add T5_0.r.v) T1_10.r T2_6.r T3_7.r T4_9.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3250
  | decide +kernel

theorem ok_root_7_9_0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_6.v).add T3_7.v).add T4_9.v).add T5_0.v) T1_10 T2_6 T3_7 T4_9 T5_0 suffix2840 = some suffix3250 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_10 T2_6 T3_7 T4_9 T5_0 suffix2841 = some suffix3250
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2974)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2842)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2842)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2842)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2842)
            · exact ok_root_7_9_0_b0
            · exact ok_root_7_9_0_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2842)
            · exact ok_root_7_9_0_b2
            · exact ok_root_7_9_0_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2842)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2842)
            · exact ok_root_7_9_0_b4
            · exact ok_root_7_9_0_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2842)
            · exact ok_root_7_9_0_b6
            · exact ok_root_7_9_0_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2973)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2969)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2968)
            · exact ok_root_7_9_0_b8
            · exact ok_root_7_9_0_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2973)
            · exact ok_root_7_9_0_b10
            · exact ok_root_7_9_0_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2974)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2974)
            · exact ok_root_7_9_0_b12
            · exact ok_root_7_9_0_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2974)
            · exact ok_root_7_9_0_b14
            · exact ok_root_7_9_0_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2975)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2975)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2975)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2975)
            · exact ok_root_7_9_0_b16
            · exact ok_root_7_9_0_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2975)
            · exact ok_root_7_9_0_b18
            · exact ok_root_7_9_0_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2975)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2975)
            · exact ok_root_7_9_0_b20
            · exact ok_root_7_9_0_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2975)
            · exact ok_root_7_9_0_b22
            · exact ok_root_7_9_0_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3206)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3198)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3197)
            · exact ok_root_7_9_0_b24
            · exact ok_root_7_9_0_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3205)
            · exact ok_root_7_9_0_b26
            · exact ok_root_7_9_0_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3249)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3248)
            · exact ok_root_7_9_0_b28
            · exact ok_root_7_9_0_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3250)
            · exact ok_root_7_9_0_b30
            · exact ok_root_7_9_0_b31

theorem ok_root_7_9_1 : run_root_7_9 T5_1 suffix3250 = some suffix3251 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3251
  | decide +kernel

theorem ok_root_7_9_2 : run_root_7_9 T5_2 suffix3251 = some suffix3251 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3251
  | decide +kernel

theorem ok_root_7_9_3 : run_root_7_9 T5_3 suffix3251 = some suffix3251 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3251
  | decide +kernel

theorem ok_root_7_9_4 : run_root_7_9 T5_4 suffix3251 = some suffix3251 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3251
  | decide +kernel

theorem ok_root_7_9_5 : run_root_7_9 T5_5 suffix3251 = some suffix3251 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3251
  | decide +kernel

theorem ok_root_7_9_6 : run_root_7_9 T5_6 suffix3251 = some suffix3251 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3251
  | decide +kernel

theorem ok_root_7_9_7 : run_root_7_9 T5_7 suffix3251 = some suffix3251 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3251
  | decide +kernel

theorem ok_root_7_9_8 : run_root_7_9 T5_8 suffix3251 = some suffix3251 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3251
  | decide +kernel

theorem ok_root_7_9_9 : run_root_7_9 T5_9 suffix3251 = some suffix3251 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3251
  | decide +kernel

theorem ok_root_7_9_10 : run_root_7_9 T5_10 suffix3251 = some suffix3252 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_10 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3252
  | decide +kernel

theorem ok_root_7_9_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_9.l.v).add T5_11.l.v) T1_10.l T2_6.l T3_7.l T4_9.l T5_11.l suffix3253 = some suffix3261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_9.l.v).add T5_11.l.v) T1_10.l T2_6.l T3_7.l T4_9.l T5_11.l ([0, 21, 21, 21, 13, 7102173400000154, 13, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3261
  | decide +kernel

theorem ok_root_7_9_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_9.l.v).add T5_11.r.v) T1_10.l T2_6.l T3_7.l T4_9.l T5_11.r suffix3261 = some suffix3270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_9.l.v).add T5_11.r.v) T1_10.l T2_6.l T3_7.l T4_9.l T5_11.r ([0, 7506519420970826, 494287161441391834, 8426114330614082, 7278757255169022, 1164800627525251478, 431501137284798114, 1642837152389666122, 6750450533181314] ++ tail) = some tail from by
      intro tail
      rfl) suffix3270
  | decide +kernel

theorem ok_root_7_9_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_9.r.v).add T5_11.l.v) T1_10.l T2_6.l T3_7.l T4_9.r T5_11.l suffix3270 = some suffix3270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_9.r.v).add T5_11.l.v) T1_10.l T2_6.l T3_7.l T4_9.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3270
  | decide +kernel

theorem ok_root_7_9_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_9.r.v).add T5_11.r.v) T1_10.l T2_6.l T3_7.l T4_9.r T5_11.r suffix3270 = some suffix3271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_9.r.v).add T5_11.r.v) T1_10.l T2_6.l T3_7.l T4_9.r T5_11.r ([2371887406212192682] ++ tail) = some tail from by
      intro tail
      rfl) suffix3271
  | decide +kernel

theorem ok_root_7_9_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_9.l.v).add T5_11.l.v) T1_10.l T2_6.l T3_7.r T4_9.l T5_11.l suffix3271 = some suffix3271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_9.l.v).add T5_11.l.v) T1_10.l T2_6.l T3_7.r T4_9.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3271
  | decide +kernel

theorem ok_root_7_9_11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_9.l.v).add T5_11.r.v) T1_10.l T2_6.l T3_7.r T4_9.l T5_11.r suffix3271 = some suffix3271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_9.l.v).add T5_11.r.v) T1_10.l T2_6.l T3_7.r T4_9.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3271
  | decide +kernel

theorem ok_root_7_9_11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_9.r.v).add T5_11.l.v) T1_10.l T2_6.l T3_7.r T4_9.r T5_11.l suffix3271 = some suffix3271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_9.r.v).add T5_11.l.v) T1_10.l T2_6.l T3_7.r T4_9.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3271
  | decide +kernel

theorem ok_root_7_9_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_9.r.v).add T5_11.r.v) T1_10.l T2_6.l T3_7.r T4_9.r T5_11.r suffix3271 = some suffix3271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_9.r.v).add T5_11.r.v) T1_10.l T2_6.l T3_7.r T4_9.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3271
  | decide +kernel

theorem ok_root_7_9_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_9.l.v).add T5_11.l.v) T1_10.l T2_6.r T3_7.l T4_9.l T5_11.l suffix3271 = some suffix3313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_9.l.v).add T5_11.l.v) T1_10.l T2_6.r T3_7.l T4_9.l T5_11.l ([0, 21, 21, 21, 21, 6977726303529978, 7848762003107270, 21, 0, 21, 21, 13, 21, 21, 21, 13, 21, 21, 21, 21, 21, 21, 21, 13, 13, 13, 13, 13, 21, 6046641734764890, 13, 7419157681269458, 21, 21, 21, 7761827569994402, 21, 21, 6538608310778690, 7761508841049494, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3313
  | decide +kernel

theorem ok_root_7_9_11_b9_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.l.l T2_6.r.l T3_7.l.l T4_9.l.l T5_11.r.l suffix3314 = some suffix3345 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.l.l T2_6.r.l T3_7.l.l T4_9.l.l T5_11.r.l ([0, 21, 6899379047758314, 21, 7691340427344570, 21, 21, 21, 6494226226842434, 21, 7444581571034142, 21, 21, 21, 21, 21, 6882117574273146, 21, 7850022121273754, 21, 21, 21, 21, 6441646629587690, 2627, 7339173863566266, 2635, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3345
  | decide +kernel

theorem ok_root_7_9_11_b9_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.l.l T2_6.r.l T3_7.l.l T4_9.l.l T5_11.r.r suffix3345 = some suffix3368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.l.l T2_6.r.l T3_7.l.l T4_9.l.l T5_11.r.r ([0, 88052395841779922, 602192828092651898, 258678248078023250, 1078403714643572882, 286861358811585386, 1227999134078736770, 6371304556038994, 7180836676189190, 241166373626492570, 1096903002075305194, 692397062553081882, 1417362030003754714, 6671046011517234, 7498135932819986, 2627, 1289985236847621738, 323048884743969266, 1354223386649171962, 6239577942747746, 492654794915010842, 7198647804967754, 475661030320511522] ++ tail) = some tail from by
      intro tail
      rfl) suffix3368
  | decide +kernel

theorem ok_root_7_9_11_b9_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.l.l T2_6.r.l T3_7.l.l T4_9.l.r T5_11.r.l suffix3368 = some suffix3369 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.l.l T2_6.r.l T3_7.l.l T4_9.l.r T5_11.r.l ([8355148066307078] ++ tail) = some tail from by
      intro tail
      rfl) suffix3369
  | decide +kernel

theorem ok_root_7_9_11_b9_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.l.l T2_6.r.l T3_7.l.l T4_9.l.r T5_11.r.r suffix3369 = some suffix3370 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.l.l T2_6.r.l T3_7.l.l T4_9.l.r T5_11.r.r ([1498799956524276266] ++ tail) = some tail from by
      intro tail
      rfl) suffix3370
  | decide +kernel

theorem ok_root_7_9_11_b9_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.l.l T2_6.r.l T3_7.l.r T4_9.l.l T5_11.r.l suffix3370 = some suffix3371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.l.l T2_6.r.l T3_7.l.r T4_9.l.l T5_11.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3371
  | decide +kernel

theorem ok_root_7_9_11_b9_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.l.l T2_6.r.l T3_7.l.r T4_9.l.l T5_11.r.r suffix3371 = some suffix3372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.l.l T2_6.r.l T3_7.l.r T4_9.l.l T5_11.r.r ([6881761100175994] ++ tail) = some tail from by
      intro tail
      rfl) suffix3372
  | decide +kernel

theorem ok_root_7_9_11_b9_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.l.l T2_6.r.l T3_7.l.r T4_9.l.r T5_11.r.l suffix3372 = some suffix3373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.l.l T2_6.r.l T3_7.l.r T4_9.l.r T5_11.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3373
  | decide +kernel

theorem ok_root_7_9_11_b9_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.l.l T2_6.r.l T3_7.l.r T4_9.l.r T5_11.r.r suffix3373 = some suffix3373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.l.l T2_6.r.l T3_7.l.r T4_9.l.r T5_11.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3373
  | decide +kernel

theorem ok_root_7_9_11_b9_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.l.l T2_6.r.r T3_7.l.l T4_9.l.l T5_11.r.l suffix3373 = some suffix3404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.l.l T2_6.r.r T3_7.l.l T4_9.l.l T5_11.r.l ([0, 6141832230923534, 5956882952981806, 7048215691652542, 7162445044018718, 21, 21, 21, 21, 5626453306634046, 131330727897751550, 6774857960419310, 367071203688312830, 21, 6555231284014782, 2623, 2663, 2663, 2635, 21, 5904716045290534, 21, 6811022238567630, 5353911568752390, 2639, 6775080812466134, 2639, 21, 5389517580807630, 21, 6511422382902902] ++ tail) = some tail from by
      intro tail
      rfl) suffix3404
  | decide +kernel

theorem ok_root_7_9_11_b9_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.l.l T2_6.r.r T3_7.l.l T4_9.l.l T5_11.r.r suffix3404 = some suffix3436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.l.l T2_6.r.r T3_7.l.l T4_9.l.l T5_11.r.r ([0, 537311064541080598, 1406620133242579474, 7399794242993862, 1200818399505030130, 5904527653399726, 6890041629228406, 151093242710990190, 968938316964253294, 1901385835868335090, 862510632557514750, 1605674270544486398, 149477897124638302, 915195335353969846, 6519815482355614, 276726748543516670, 2635, 2631, 2635, 2631, 5693610408029162, 690311088253102682, 6872664032296142, 43015991327726758, 2639, 2631, 2635, 2631, 122122193854787030, 986989192630381530, 6467262027853582, 33418260008001534] ++ tail) = some tail from by
      intro tail
      rfl) suffix3436
  | decide +kernel

theorem ok_root_7_9_11_b9_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.l.l T2_6.r.r T3_7.l.l T4_9.l.r T5_11.r.l suffix3436 = some suffix3461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.l.l T2_6.r.r T3_7.l.l T4_9.l.r T5_11.r.l ([0, 7906237791239846, 8319645790666590, 8847878504144878, 810268388101201406, 1, 21, 1, 638409300700536830, 945463796171046910, 8082425470004830, 8575097015353046, 117092822070591326, 783537348687175118, 21, 7638189393812894, 21, 44480972263005838, 251091494215659518, 602618289638699006, 576151506257829886, 945754367267815390, 1, 7505792455495510, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3461
  | decide +kernel

theorem ok_root_7_9_11_b9_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.l.l T2_6.r.r T3_7.l.l T4_9.l.r T5_11.r.r suffix3461 = some suffix3489 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.l.l T2_6.r.r T3_7.l.l T4_9.l.r T5_11.r.r ([0, 926912983437679934, 1678820435531144018, 1454054187590491222, 133870774854360598, 5, 1134051215576276990, 1913182558544207430, 1562430316646244022, 2147643018667105494, 223783776118243326, 881361943854587598, 1, 945191590752689294, 1751080605711342194, 1463290325429656562, 1967482180196113034, 25938585765027278, 926513139573332938, 809890319846874310, 2635, 2631, 1571754466758123134, 2192943129248668774, 88825586830991358, 791448547001114262, 692998721461296910, 1390845334418103582] ++ tail) = some tail from by
      intro tail
      rfl) suffix3489
  | decide +kernel

theorem ok_root_7_9_11_b9_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.l.l T2_6.r.r T3_7.l.r T4_9.l.l T5_11.r.l suffix3489 = some suffix3490 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.l.l T2_6.r.r T3_7.l.r T4_9.l.l T5_11.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3490
  | decide +kernel

theorem ok_root_7_9_11_b9_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.l.l T2_6.r.r T3_7.l.r T4_9.l.l T5_11.r.r suffix3490 = some suffix3491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.l.l T2_6.r.r T3_7.l.r T4_9.l.l T5_11.r.r ([6458672512535902] ++ tail) = some tail from by
      intro tail
      rfl) suffix3491
  | decide +kernel

theorem ok_root_7_9_11_b9_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.l.l T2_6.r.r T3_7.l.r T4_9.l.r T5_11.r.l suffix3491 = some suffix3492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.l.l T2_6.r.r T3_7.l.r T4_9.l.r T5_11.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3492
  | decide +kernel

theorem ok_root_7_9_11_b9_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.l.l T2_6.r.r T3_7.l.r T4_9.l.r T5_11.r.r suffix3492 = some suffix3493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.l.l T2_6.r.r T3_7.l.r T4_9.l.r T5_11.r.r ([287045509154086734] ++ tail) = some tail from by
      intro tail
      rfl) suffix3493
  | decide +kernel

theorem ok_root_7_9_11_b9_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.l.r T2_6.r.l T3_7.l.l T4_9.l.l T5_11.r.l suffix3493 = some suffix3526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.l.r T2_6.r.l T3_7.l.l T4_9.l.l T5_11.r.l ([0, 6759152078211082, 6830002516641226, 7753393301789002, 170169214064392106, 21, 6530359669082330, 21, 7374998772283842, 2623, 2627, 2643, 2643, 21, 6098943047649810, 21, 7084375381437170, 303865430074631442, 979493335500047030, 13, 1025729997467981130, 6319450598713442, 6284704853894818, 13, 13, 2643, 2643, 2643, 2643, 5870480362097090, 5677267537635410, 6979027836914378, 7093703823911378] ++ tail) = some tail from by
      intro tail
      rfl) suffix3526
  | decide +kernel

theorem ok_root_7_9_11_b9_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.l.r T2_6.r.l T3_7.l.l T4_9.l.l T5_11.r.r suffix3526 = some suffix3559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.l.r T2_6.r.l T3_7.l.l T4_9.l.l T5_11.r.r ([0, 673459668035089206, 1551740648607142246, 971765761322259954, 1696699865205052634, 6539577247111018, 682158694863345098, 124662447083624618, 953254126240667474, 2627, 2627, 2627, 1687630904379315594, 5967290060581098, 771693524441610026, 7243023323134514, 646824539354830994, 1677648035092422766, 2344250796466376710, 1597766315299591022, 2165219774101983734, 573817526112146602, 1244959423832060654, 665050602002396818, 1291059608965616954, 2627, 2595801069755228166, 2627, 2345346175525196206, 356848371397871122, 1262296016482387002, 259453956689115162, 1043150566345152026] ++ tail) = some tail from by
      intro tail
      rfl) suffix3559
  | decide +kernel

theorem ok_root_7_9_11_b9_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.l.r T2_6.r.l T3_7.l.l T4_9.l.r T5_11.r.l suffix3559 = some suffix3585 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.l.r T2_6.r.l T3_7.l.l T4_9.l.r T5_11.r.l ([0, 13, 711084687396706538, 13, 13, 17134521140910770, 8505458114010142, 378064613696084714, 459366814774910078, 1035686598064216834, 21, 7942294468951010, 21, 386763666453699630, 13, 13, 13, 13, 459059294982888098, 981635181792458962, 13, 1382604712548907466, 13, 8233114849721130, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3585
  | decide +kernel

theorem ok_root_7_9_11_b9_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.l.r T2_6.r.l T3_7.l.l T4_9.l.r T5_11.r.r suffix3585 = some suffix3586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.l.r T2_6.r.l T3_7.l.l T4_9.l.r T5_11.r.r ([1606904879962396618] ++ tail) = some tail from by
      intro tail
      rfl) suffix3586
  | decide +kernel

theorem ok_root_7_9_11_b9_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.l.r T2_6.r.l T3_7.l.r T4_9.l.l T5_11.r.l suffix3586 = some suffix3587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.l.r T2_6.r.l T3_7.l.r T4_9.l.l T5_11.r.l ([6442277847157042] ++ tail) = some tail from by
      intro tail
      rfl) suffix3587
  | decide +kernel

theorem ok_root_7_9_11_b9_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.l.r T2_6.r.l T3_7.l.r T4_9.l.l T5_11.r.r suffix3587 = some suffix3588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.l.r T2_6.r.l T3_7.l.r T4_9.l.l T5_11.r.r ([6214224490596418] ++ tail) = some tail from by
      intro tail
      rfl) suffix3588
  | decide +kernel

theorem ok_root_7_9_11_b9_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.l.r T2_6.r.l T3_7.l.r T4_9.l.r T5_11.r.l suffix3588 = some suffix3589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.l.r T2_6.r.l T3_7.l.r T4_9.l.r T5_11.r.l ([7330845854730962] ++ tail) = some tail from by
      intro tail
      rfl) suffix3589
  | decide +kernel

theorem ok_root_7_9_11_b9_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.l.r T2_6.r.l T3_7.l.r T4_9.l.r T5_11.r.r suffix3589 = some suffix3590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.l.r T2_6.r.l T3_7.l.r T4_9.l.r T5_11.r.r ([538940663819934306] ++ tail) = some tail from by
      intro tail
      rfl) suffix3590
  | decide +kernel

theorem ok_root_7_9_11_b9_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.l.r T2_6.r.r T3_7.l.l T4_9.l.l T5_11.r.l suffix3590 = some suffix3623 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.l.r T2_6.r.r T3_7.l.l T4_9.l.l T5_11.r.l ([0, 2623, 2623, 2623, 2623, 21, 5601474149428098, 21, 6767290671967326, 302231061398552102, 2623, 33788190903881726, 2623, 21, 4932275287416190, 21, 6406092294786638, 2623, 2623, 2623, 2623, 5355483576552274, 2663, 6653219939847238, 2643, 1324671690843618090, 2623, 727290142501690950, 2623, 4695226651925846, 2663, 6292145957367350, 2663] ++ tail) = some tail from by
      intro tail
      rfl) suffix3623
  | decide +kernel

theorem ok_root_7_9_11_b9_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.l.r T2_6.r.r T3_7.l.l T4_9.l.l T5_11.r.r suffix3623 = some suffix3656 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.l.r T2_6.r.r T3_7.l.l T4_9.l.l T5_11.r.r ([0, 2627, 2627, 2627, 2627, 50312084421913266, 2655, 2663, 2655, 2651, 2651, 2639, 2631, 292740181963779278, 1243272322134559346, 2663, 2655, 2627, 2627, 2627, 2627, 2663, 2655, 2663, 2655, 2651, 2651, 2647, 2651, 2663, 2651, 2663, 2651] ++ tail) = some tail from by
      intro tail
      rfl) suffix3656
  | decide +kernel

theorem ok_root_7_9_11_b9_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.l.r T2_6.r.r T3_7.l.l T4_9.l.r T5_11.r.l suffix3656 = some suffix3689 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.l.r T2_6.r.r T3_7.l.l T4_9.l.r T5_11.r.l ([0, 8408305346088518, 135107426864340494, 531424107586682390, 1062848675023387838, 21, 7779197104422230, 21, 80738742108692046, 368431709258756094, 2639, 1080352414329155102, 1355414961916747262, 21, 7629203567726414, 21, 188780731294965758, 710961230891043934, 1026723592949955402, 1238128463149251578, 1499697975864580946, 7726677481524550, 8030391957658894, 8707818983571070, 297193350744776134, 1318378986478243014, 2643, 9, 1868447087437482962, 7567995087621942, 7867156789473182, 296717828534366070, 450227312676822926] ++ tail) = some tail from by
      intro tail
      rfl) suffix3689
  | decide +kernel

theorem ok_root_7_9_11_b9_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.l.r T2_6.r.r T3_7.l.l T4_9.l.r T5_11.r.r suffix3689 = some suffix3722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.l.r T2_6.r.r T3_7.l.l T4_9.l.r T5_11.r.r ([0, 2635, 2635, 1607687267172752186, 2111817502173436346, 89156449543920934, 1034736131805027050, 873125651282926678, 1444889071129205474, 2639, 2631, 1841970675892706574, 2382402451182476202, 2663, 2635, 729291684222869214, 1463105461556354230, 1778921325071644930, 2508257839760283346, 1959064992229825002, 2400312039823120522, 368599983462554594, 1336627175050189186, 1080502614791035810, 1643223595301739026, 2647, 2647, 2229069274801773370, 2697654656599144986, 2663, 2663, 972776673760026190, 1688532007891508218] ++ tail) = some tail from by
      intro tail
      rfl) suffix3722
  | decide +kernel

theorem ok_root_7_9_11_b9_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.l.r T2_6.r.r T3_7.l.r T4_9.l.l T5_11.r.l suffix3722 = some suffix3743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.l.r T2_6.r.r T3_7.l.r T4_9.l.l T5_11.r.l ([0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 5390659974679338, 21, 6459607922387946, 21, 21, 21, 4880048468118662, 21, 6142579055856950, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3743
  | decide +kernel

theorem ok_root_7_9_11_b9_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.l.r T2_6.r.r T3_7.l.r T4_9.l.l T5_11.r.r suffix3743 = some suffix3770 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.l.r T2_6.r.r T3_7.l.r T4_9.l.l T5_11.r.r ([0, 5636804919004002, 257741704689904258, 6609013094657038, 6626816186497994, 5108515436096694, 437392455741066170, 6283110917959014, 6203989550017918, 21, 6256886216387798, 5100552675494514, 590638873136867562, 6451005475752826, 6451358241176258, 21, 59337331128814210, 21, 6380645732227946, 121604169058225146, 743162438947883610, 6037077881531678, 5870107382467822, 17, 17, 21, 6028393964727430] ++ tail) = some tail from by
      intro tail
      rfl) suffix3770
  | decide +kernel

theorem ok_root_7_9_11_b9_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.l.r T2_6.r.r T3_7.l.r T4_9.l.r T5_11.r.l suffix3770 = some suffix3771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.l.r T2_6.r.r T3_7.l.r T4_9.l.r T5_11.r.l ([7207304962804998] ++ tail) = some tail from by
      intro tail
      rfl) suffix3771
  | decide +kernel

theorem ok_root_7_9_11_b9_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.l.r T2_6.r.r T3_7.l.r T4_9.l.r T5_11.r.r suffix3771 = some suffix3794 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.l.r T2_6.r.r T3_7.l.r T4_9.l.r T5_11.r.r ([0, 7444911956171990, 268785726454242374, 233280364892658998, 7259794403343918, 7471029828066966, 8188138010787638, 737647913517194614, 7083967560392070, 7533207650499710, 457998749499661146, 377527708776668350, 5, 21, 7286857503317046, 7312866970295846, 7585786731978326, 35456352285368134, 872905646012374278, 21, 7066577103592798, 21, 188033185236393430] ++ tail) = some tail from by
      intro tail
      rfl) suffix3794
  | decide +kernel

theorem ok_root_7_9_11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_9.l.v).add T5_11.r.v) T1_10.l T2_6.r T3_7.l T4_9.l T5_11.r suffix3313 = some suffix3794 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_10.l T2_6.r T3_7.l T4_9.l T5_11.r suffix3314 = some suffix3794
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix3493)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3373)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3370)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3368)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3345)
            · exact ok_root_7_9_11_b9_b0
            · exact ok_root_7_9_11_b9_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3369)
            · exact ok_root_7_9_11_b9_b2
            · exact ok_root_7_9_11_b9_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3372)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3371)
            · exact ok_root_7_9_11_b9_b4
            · exact ok_root_7_9_11_b9_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3373)
            · exact ok_root_7_9_11_b9_b6
            · exact ok_root_7_9_11_b9_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3489)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3436)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3404)
            · exact ok_root_7_9_11_b9_b8
            · exact ok_root_7_9_11_b9_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3461)
            · exact ok_root_7_9_11_b9_b10
            · exact ok_root_7_9_11_b9_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3491)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3490)
            · exact ok_root_7_9_11_b9_b12
            · exact ok_root_7_9_11_b9_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3492)
            · exact ok_root_7_9_11_b9_b14
            · exact ok_root_7_9_11_b9_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3590)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3586)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3559)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3526)
            · exact ok_root_7_9_11_b9_b16
            · exact ok_root_7_9_11_b9_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3585)
            · exact ok_root_7_9_11_b9_b18
            · exact ok_root_7_9_11_b9_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3588)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3587)
            · exact ok_root_7_9_11_b9_b20
            · exact ok_root_7_9_11_b9_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3589)
            · exact ok_root_7_9_11_b9_b22
            · exact ok_root_7_9_11_b9_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3722)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3656)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3623)
            · exact ok_root_7_9_11_b9_b24
            · exact ok_root_7_9_11_b9_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3689)
            · exact ok_root_7_9_11_b9_b26
            · exact ok_root_7_9_11_b9_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3770)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3743)
            · exact ok_root_7_9_11_b9_b28
            · exact ok_root_7_9_11_b9_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3771)
            · exact ok_root_7_9_11_b9_b30
            · exact ok_root_7_9_11_b9_b31

theorem ok_root_7_9_11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_9.r.v).add T5_11.l.v) T1_10.l T2_6.r T3_7.l T4_9.r T5_11.l suffix3794 = some suffix3795 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_9.r.v).add T5_11.l.v) T1_10.l T2_6.r T3_7.l T4_9.r T5_11.l ([8557267730828806] ++ tail) = some tail from by
      intro tail
      rfl) suffix3795
  | decide +kernel

theorem ok_root_7_9_11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_9.r.v).add T5_11.r.v) T1_10.l T2_6.r T3_7.l T4_9.r T5_11.r suffix3795 = some suffix3805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_9.r.v).add T5_11.r.v) T1_10.l T2_6.r T3_7.l T4_9.r T5_11.r ([0, 1089474118731963638, 1107787085361913854, 2219621662322597166, 1098701988335459382, 2183417927108139482, 1472183328714784238, 2354879802449599670, 116485952016596990, 1480689109163842910] ++ tail) = some tail from by
      intro tail
      rfl) suffix3805
  | decide +kernel

theorem ok_root_7_9_11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_9.l.v).add T5_11.l.v) T1_10.l T2_6.r T3_7.r T4_9.l T5_11.l suffix3805 = some suffix3806 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_9.l.v).add T5_11.l.v) T1_10.l T2_6.r T3_7.r T4_9.l T5_11.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3806
  | decide +kernel


end MUB6Joint.Seed0Native.Slab10_06
