import MUB6Joint.FirstArithmetic.Parts.Slab10_07.Part002

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab10_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_7_9_11_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_7.r.v).add T4_9.r.v).add T5_11.r.v) T1_10.r T2_7.r T3_7.r T4_9.r T5_11.r suffix3149 = some suffix3149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_7.r.v).add T4_9.r.v).add T5_11.r.v) T1_10.r T2_7.r T3_7.r T4_9.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3149
  | decide +kernel

theorem ok_root_7_9_11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_7.v).add T3_7.v).add T4_9.v).add T5_11.v) T1_10 T2_7 T3_7 T4_9 T5_11 suffix2603 = some suffix3149 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_10 T2_7 T3_7 T4_9 T5_11 suffix2604 = some suffix3149
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2831)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2830)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2826)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2817)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2608)
            · exact ok_root_7_9_11_b0
            · exact ok_root_7_9_11_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2818)
            · exact ok_root_7_9_11_b2
            · exact ok_root_7_9_11_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2829)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2826)
            · exact ok_root_7_9_11_b4
            · exact ok_root_7_9_11_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2829)
            · exact ok_root_7_9_11_b6
            · exact ok_root_7_9_11_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2831)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2831)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2830)
            · exact ok_root_7_9_11_b8
            · exact ok_root_7_9_11_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2831)
            · exact ok_root_7_9_11_b10
            · exact ok_root_7_9_11_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2831)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2831)
            · exact ok_root_7_9_11_b12
            · exact ok_root_7_9_11_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2831)
            · exact ok_root_7_9_11_b14
            · exact ok_root_7_9_11_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3147)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3077)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3071)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2832)
            · exact ok_root_7_9_11_b16
            · exact ok_root_7_9_11_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3071)
            · exact ok_root_7_9_11_b18
            · exact ok_root_7_9_11_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3143)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3077)
            · exact ok_root_7_9_11_b20
            · exact ok_root_7_9_11_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3143)
            · exact ok_root_7_9_11_b22
            · exact ok_root_7_9_11_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3148)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3148)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3147)
            · exact ok_root_7_9_11_b24
            · exact ok_root_7_9_11_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3148)
            · exact ok_root_7_9_11_b26
            · exact ok_root_7_9_11_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3149)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3148)
            · exact ok_root_7_9_11_b28
            · exact ok_root_7_9_11_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3149)
            · exact ok_root_7_9_11_b30
            · exact ok_root_7_9_11_b31

theorem ok_root_7_9 : run_root_7 T4_9 suffix532 = some suffix3149 := by
  have h12 : allH [] run_root_7_9 suffix3149 = some suffix3149 := rfl
  have h11 := prepend (f := run_root_7_9) ok_root_7_9_11 h12
  have h10 := prepend (f := run_root_7_9) ok_root_7_9_10 h11
  have h9 := prepend (f := run_root_7_9) ok_root_7_9_9 h10
  have h8 := prepend (f := run_root_7_9) ok_root_7_9_8 h9
  have h7 := prepend (f := run_root_7_9) ok_root_7_9_7 h8
  have h6 := prepend (f := run_root_7_9) ok_root_7_9_6 h7
  have h5 := prepend (f := run_root_7_9) ok_root_7_9_5 h6
  have h4 := prepend (f := run_root_7_9) ok_root_7_9_4 h5
  have h3 := prepend (f := run_root_7_9) ok_root_7_9_3 h4
  have h2 := prepend (f := run_root_7_9) ok_root_7_9_2 h3
  have h1 := prepend (f := run_root_7_9) ok_root_7_9_1 h2
  have h0 := prepend (f := run_root_7_9) ok_root_7_9_0 h1
  exact h0

theorem ok_root_7_10 : run_root_7 T4_10 suffix3149 = some suffix3156 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_10 ([0, 3565041710893374630, 4051131720659901774, 3816777260438920278, 4059909784248261790, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3156
  | decide +kernel

theorem ok_root_7_11 : run_root_7 T4_11 suffix3156 = some suffix3157 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_11 ([3191867567228591222] ++ tail) = some tail from by
      intro tail
      rfl) suffix3157
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix403 = some suffix3157 := by
  have h12 : allH [] run_root_7 suffix3157 = some suffix3157 := rfl
  have h11 := prepend (f := run_root_7) ok_root_7_11 h12
  have h10 := prepend (f := run_root_7) ok_root_7_10 h11
  have h9 := prepend (f := run_root_7) ok_root_7_9 h10
  have h8 := prepend (f := run_root_7) ok_root_7_8 h9
  have h7 := prepend (f := run_root_7) ok_root_7_7 h8
  have h6 := prepend (f := run_root_7) ok_root_7_6 h7
  have h5 := prepend (f := run_root_7) ok_root_7_5 h6
  have h4 := prepend (f := run_root_7) ok_root_7_4 h5
  have h3 := prepend (f := run_root_7) ok_root_7_3 h4
  have h2 := prepend (f := run_root_7) ok_root_7_2 h3
  have h1 := prepend (f := run_root_7) ok_root_7_1 h2
  have h0 := prepend (f := run_root_7) ok_root_7_0 h1
  exact h0

theorem ok_root_8 : run_root T3_8 suffix3157 = some suffix3173 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 0, 0, 2215769579120922934, 0, 0, 0, 0, 1239371576492425214, 0, 1708057271253053438, 4149462163980819710, 0, 2091232976716692478, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3173
  | decide +kernel

noncomputable def run_root_9 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_10.v).add T2_7.v).add T3_9.v).add v.v) T1_10 T2_7 T3_9 v L5

noncomputable def run_root_9_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_7.v).add T3_9.v).add T4_0.v).add v.v) T1_10 T2_7 T3_9 T4_0 v

theorem ok_root_9_0_0 : run_root_9_0 T5_0 suffix3173 = some suffix3173 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3173
  | decide +kernel

theorem ok_root_9_0_1 : run_root_9_0 T5_1 suffix3173 = some suffix3173 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3173
  | decide +kernel

theorem ok_root_9_0_2 : run_root_9_0 T5_2 suffix3173 = some suffix3173 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3173
  | decide +kernel

theorem ok_root_9_0_3 : run_root_9_0 T5_3 suffix3173 = some suffix3186 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_3 ([0, 2317676172391486254, 2263624146410541702, 1299827343385191730, 1317859248181617778, 5, 2732226922607080430, 1876358198144055002, 0, 1858247472108008930, 1097138903154693970, 2236672642117539786, 1444179424676362594] ++ tail) = some tail from by
      intro tail
      rfl) suffix3186
  | decide +kernel

theorem ok_root_9_0_4_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_10.l T2_7.l T3_9.l T4_0.l T5_4.l suffix3187 = some suffix3188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_10.l T2_7.l T3_9.l T4_0.l T5_4.l ([2587725247538061318] ++ tail) = some tail from by
      intro tail
      rfl) suffix3188
  | decide +kernel

theorem ok_root_9_0_4_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_10.l T2_7.l T3_9.l T4_0.l T5_4.r suffix3188 = some suffix3188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_10.l T2_7.l T3_9.l T4_0.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3188
  | decide +kernel

theorem ok_root_9_0_4_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_10.l T2_7.l T3_9.l T4_0.r T5_4.l suffix3188 = some suffix3189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_10.l T2_7.l T3_9.l T4_0.r T5_4.l ([2389698736375103494] ++ tail) = some tail from by
      intro tail
      rfl) suffix3189
  | decide +kernel

theorem ok_root_9_0_4_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_10.l T2_7.l T3_9.l T4_0.r T5_4.r suffix3189 = some suffix3189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_10.l T2_7.l T3_9.l T4_0.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3189
  | decide +kernel

theorem ok_root_9_0_4_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_10.l T2_7.l T3_9.r T4_0.l T5_4.l suffix3189 = some suffix3190 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_10.l T2_7.l T3_9.r T4_0.l T5_4.l ([1416771683583763070] ++ tail) = some tail from by
      intro tail
      rfl) suffix3190
  | decide +kernel

theorem ok_root_9_0_4_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_10.l T2_7.l T3_9.r T4_0.l T5_4.r suffix3190 = some suffix3190 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_10.l T2_7.l T3_9.r T4_0.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3190
  | decide +kernel

theorem ok_root_9_0_4_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_10.l T2_7.l T3_9.r T4_0.r T5_4.l suffix3190 = some suffix3191 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_10.l T2_7.l T3_9.r T4_0.r T5_4.l ([1218885892964139326] ++ tail) = some tail from by
      intro tail
      rfl) suffix3191
  | decide +kernel

theorem ok_root_9_0_4_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_10.l T2_7.l T3_9.r T4_0.r T5_4.r suffix3191 = some suffix3191 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_10.l T2_7.l T3_9.r T4_0.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3191
  | decide +kernel

theorem ok_root_9_0_4_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_10.l T2_7.r T3_9.l T4_0.l T5_4.l suffix3191 = some suffix3196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_10.l T2_7.r T3_9.l T4_0.l T5_4.l ([0, 2650591250666755062, 2812606879069589726, 5, 2983840116276991098] ++ tail) = some tail from by
      intro tail
      rfl) suffix3196
  | decide +kernel

theorem ok_root_9_0_4_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_10.l T2_7.r T3_9.l T4_0.l T5_4.r suffix3196 = some suffix3198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_10.l T2_7.r T3_9.l T4_0.l T5_4.r ([0, 3325920848379908334] ++ tail) = some tail from by
      intro tail
      rfl) suffix3198
  | decide +kernel

theorem ok_root_9_0_4_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_10.l T2_7.r T3_9.l T4_0.r T5_4.l suffix3198 = some suffix3204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_10.l T2_7.r T3_9.l T4_0.r T5_4.l ([0, 2452872723437777406, 1, 2705144309740475738, 2876571967828267510, 2337366937351381070] ++ tail) = some tail from by
      intro tail
      rfl) suffix3204
  | decide +kernel

theorem ok_root_9_0_4_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_10.l T2_7.r T3_9.l T4_0.r T5_4.r suffix3204 = some suffix3207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_10.l T2_7.r T3_9.l T4_0.r T5_4.r ([0, 2876405172040384518, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3207
  | decide +kernel

theorem ok_root_9_0_4_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_10.l T2_7.r T3_9.r T4_0.l T5_4.l suffix3207 = some suffix3273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_10.l T2_7.r T3_9.r T4_0.l T5_4.l ([0, 2379935442779772386, 2496765373647811610, 2110053639371617506, 2172928438712291974, 1389380761580992106, 1362148392592114786, 2776067500264134258, 2470420490468988698, 0, 5, 2712929518506480778, 2542179592970442098, 2470069665024447302, 2658824445375813146, 2604667115470542026, 2406913266153428354, 2289740850399556510, 5, 5, 2677331510448625154, 5, 2820918761521944218, 2641205587114727314, 2587074757258122794, 1948056453222766138, 1713913742925763642, 5, 5, 5, 2083225967165183690, 2172663937311447234, 2235336418056632234, 1758772387400218754, 0, 9, 2451395074299778346, 2199598029546452450, 2055377576117531690, 9, 9, 9, 1785003101297583306, 2757824094266202082, 2739607617746826954, 2514937568961763314, 2424698828897670754, 9, 9, 2298562322383345810, 2154289096691250962, 1938477680240457058, 1614719772451149418, 1281462720356537410, 21, 21, 5, 2253808419167278922, 2011071264008968274, 1794916452189345554, 9, 2019436529499248530, 1659737673826310378, 1290416593121056650, 1804363387056953066, 520987160443099298] ++ tail) = some tail from by
      intro tail
      rfl) suffix3273
  | decide +kernel

theorem ok_root_9_0_4_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_10.l T2_7.r T3_9.r T4_0.l T5_4.r suffix3273 = some suffix3329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_10.l T2_7.r T3_9.r T4_0.l T5_4.r ([0, 2298765641707159558, 1424873714186150326, 3027759391685219418, 0, 13, 2334891745638445238, 2523488174832391022, 2136522049643565430, 2001361412837187590, 2857000678671258906, 13, 2641241617721201630, 2569052898675724310, 2820707973368689954, 2739485078035264422, 2514859387940508598, 2343555974574911726, 1407704736920236414, 2101407916543186162, 2316929487586989538, 1858108069708305642, 1560897492542050886, 0, 2163376795998912518, 2351950956306429474, 2504449177515271282, 0, 2370207324683711446, 2270987597257065062, 1893133966740906534, 1730881535426068486, 2189904889655714890, 1613717086819304150, 1424399120300294302, 2667400704876213642, 2586173398611391530, 2435, 2435, 2505099431268546042, 2414851731609437354, 2435, 1775565258557514470, 1006708388212101590, 21, 2127576053537838562, 1974304484947670050, 1425630719081714906, 1141842825089479270, 1875172087090665010, 1730916419224917162, 862496039385765186, 547121383924064934, 1604073046994100414, 1624290453656442018, 7542348653622970] ++ tail) = some tail from by
      intro tail
      rfl) suffix3329
  | decide +kernel

theorem ok_root_9_0_4_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_10.l T2_7.r T3_9.r T4_0.r T5_4.l suffix3329 = some suffix3444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_10.l T2_7.r T3_9.r T4_0.r T5_4.l ([0, 1714229401832952726, 1615194684325478406, 738113739249721574, 1044015739908096006, 718924847573509514, 286623822157488694, 8160690432992610, 8161110581470062, 2119808076608444002, 0, 2209406046433186930, 1930368438203584646, 1354949841804857894, 1161242503975952390, 1903090929116386418, 1524877268848300230, 243124010525716854, 431800127575465990, 2470675894432175906, 2335735525316498722, 1913342486181320442, 1427640650031354806, 2299486229130909594, 2435, 1310299820488923146, 2443, 1327497510452728446, 1327219772189840770, 827598003480277662, 63050255775978650, 17873658942227094, 5, 1795787578079712778, 17, 1777543987414964226, 1399545646523881042, 17, 531424134879499890, 1292530708107752930, 0, 17, 1, 270214892418753746, 90071250439860902, 17, 17, 17, 711567229630244602, 17, 17, 17, 881511255469562010, 0, 1452625293180466418, 1042798345565680062, 8408170394625154, 8214947786277414, 925589534166349298, 421125400250901198, 7958903478486722, 7840482238284978, 513407651367901502, 2435, 477379733899327986, 2435, 7983721325009770, 2435, 8805665897810370, 2435, 575285949475329458, 143050860204282638, 8549018872604234, 8434832512132242, 21, 21, 21, 21, 1327289560756918458, 638657375238100682, 216171572846393762, 8997524154681226, 467343907538082314, 8073987628890090, 8688900983253626, 8539616217057434, 8986629014210906, 0, 8776981620278930, 8636518712652994, 17, 8838484366186082, 8433538797074442, 8328260353635954, 21, 53583926261708706, 477379344833522218, 288228546620692546, 729123646860654810, 36026220339723122, 8846696402049402, 522036782162246354, 584929104969234842, 17, 8654278502540762, 21, 21, 135106580456392794, 8890917904353946, 8776800455948594, 17, 927309740378166698, 8345923956709818, 8258271489091682, 8574525778495658] ++ tail) = some tail from by
      intro tail
      rfl) suffix3444
  | decide +kernel

theorem ok_root_9_0_4_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_10.l T2_7.r T3_9.r T4_0.r T5_4.r suffix3444 = some suffix3570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_10.l T2_7.r T3_9.r T4_0.r T5_4.r ([0, 1876095577094094854, 1, 574599433089056774, 8143955887321334, 0, 1, 1, 1, 1, 1479744420325015558, 1506669071563907078, 746585624549064710, 1, 2083834018427605238, 1903496415591809030, 1134907077326143710, 1, 2435, 1533998901816344582, 2443, 531055170611826694, 800457658004046126, 107725748804239646, 1390873411491828550, 1300651884961358302, 801640550281642910, 1, 917977858524427158, 881746750947541518, 342273233579205730, 153122323743474246, 0, 1, 1, 1, 1533813951465734150, 800769539024015366, 1, 1, 0, 1, 1, 1, 1, 1, 1, 17, 594412366988694826, 1, 1, 1, 1, 378301393992009194, 1, 1, 0, 970670519653097478, 1132711955747340294, 8056849613164582, 404043599881785350, 213863472334118918, 610109672542736390, 7726394737406686, 7612260075680046, 2435, 2435, 2435, 8470153012302182, 2435, 2435, 2435, 35007317355262982, 223944129193255286, 286853786144915494, 8329407977095934, 8223974919139718, 21, 21, 21, 21, 215425112815203346, 296226022882050646, 8812994878580122, 8646032106669030, 7889492595246506, 7735741046399934, 8399101849470706, 8276132481922402, 223433799881191430, 0, 8522396927439654, 1, 1, 1, 8240539799368954, 323211107550360626, 305530573458241186, 1, 333027331733673594, 449857219668735266, 783026293879502794, 809933697053431514, 107679915385550778, 431561037188167282, 620834962844473490, 647759975384291226, 8575259526894730, 1, 21, 21, 9006031140288218, 17890243897881970, 17, 1, 8680240875739098, 8592460250592922, 332807197479786626, 368739366324688794, 638621316072600842, 576337605072556694, 549438231899817090, 8153022703945434, 8003806430815546, 8557207879591818, 8522297882670674] ++ tail) = some tail from by
      intro tail
      rfl) suffix3570
  | decide +kernel

theorem ok_root_9_0_4_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_10.r T2_7.l T3_9.l T4_0.l T5_4.l suffix3570 = some suffix3570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_10.r T2_7.l T3_9.l T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3570
  | decide +kernel

theorem ok_root_9_0_4_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_10.r T2_7.l T3_9.l T4_0.l T5_4.r suffix3570 = some suffix3570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_10.r T2_7.l T3_9.l T4_0.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3570
  | decide +kernel

theorem ok_root_9_0_4_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_10.r T2_7.l T3_9.l T4_0.r T5_4.l suffix3570 = some suffix3570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_10.r T2_7.l T3_9.l T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3570
  | decide +kernel

theorem ok_root_9_0_4_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_10.r T2_7.l T3_9.l T4_0.r T5_4.r suffix3570 = some suffix3570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_10.r T2_7.l T3_9.l T4_0.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3570
  | decide +kernel

theorem ok_root_9_0_4_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_10.r T2_7.l T3_9.r T4_0.l T5_4.l suffix3570 = some suffix3570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_10.r T2_7.l T3_9.r T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3570
  | decide +kernel

theorem ok_root_9_0_4_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_10.r T2_7.l T3_9.r T4_0.l T5_4.r suffix3570 = some suffix3570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_10.r T2_7.l T3_9.r T4_0.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3570
  | decide +kernel

theorem ok_root_9_0_4_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_10.r T2_7.l T3_9.r T4_0.r T5_4.l suffix3570 = some suffix3570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_10.r T2_7.l T3_9.r T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3570
  | decide +kernel

theorem ok_root_9_0_4_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_10.r T2_7.l T3_9.r T4_0.r T5_4.r suffix3570 = some suffix3570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_10.r T2_7.l T3_9.r T4_0.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3570
  | decide +kernel

theorem ok_root_9_0_4_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_10.r T2_7.r T3_9.l T4_0.l T5_4.l suffix3570 = some suffix3570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_10.r T2_7.r T3_9.l T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3570
  | decide +kernel

theorem ok_root_9_0_4_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_10.r T2_7.r T3_9.l T4_0.l T5_4.r suffix3570 = some suffix3570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_10.r T2_7.r T3_9.l T4_0.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3570
  | decide +kernel

theorem ok_root_9_0_4_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_10.r T2_7.r T3_9.l T4_0.r T5_4.l suffix3570 = some suffix3570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_10.r T2_7.r T3_9.l T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3570
  | decide +kernel

theorem ok_root_9_0_4_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_10.r T2_7.r T3_9.l T4_0.r T5_4.r suffix3570 = some suffix3570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_10.r T2_7.r T3_9.l T4_0.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3570
  | decide +kernel

theorem ok_root_9_0_4_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_10.r T2_7.r T3_9.r T4_0.l T5_4.l suffix3570 = some suffix3570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_10.r T2_7.r T3_9.r T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3570
  | decide +kernel

theorem ok_root_9_0_4_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_10.r T2_7.r T3_9.r T4_0.l T5_4.r suffix3570 = some suffix3570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_10.r T2_7.r T3_9.r T4_0.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3570
  | decide +kernel

theorem ok_root_9_0_4_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_10.r T2_7.r T3_9.r T4_0.r T5_4.l suffix3570 = some suffix3571 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_10.r T2_7.r T3_9.r T4_0.r T5_4.l ([8433962264163882] ++ tail) = some tail from by
      intro tail
      rfl) suffix3571
  | decide +kernel

theorem ok_root_9_0_4_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_10.r T2_7.r T3_9.r T4_0.r T5_4.r suffix3571 = some suffix3571 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_10.r T2_7.r T3_9.r T4_0.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3571
  | decide +kernel

theorem ok_root_9_0_4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_7.v).add T3_9.v).add T4_0.v).add T5_4.v) T1_10 T2_7 T3_9 T4_0 T5_4 suffix3186 = some suffix3571 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_10 T2_7 T3_9 T4_0 T5_4 suffix3187 = some suffix3571
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix3570)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3191)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3189)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3188)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3188)
            · exact ok_root_9_0_4_b0
            · exact ok_root_9_0_4_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3189)
            · exact ok_root_9_0_4_b2
            · exact ok_root_9_0_4_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3190)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3190)
            · exact ok_root_9_0_4_b4
            · exact ok_root_9_0_4_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3191)
            · exact ok_root_9_0_4_b6
            · exact ok_root_9_0_4_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3207)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3198)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3196)
            · exact ok_root_9_0_4_b8
            · exact ok_root_9_0_4_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3204)
            · exact ok_root_9_0_4_b10
            · exact ok_root_9_0_4_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3329)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3273)
            · exact ok_root_9_0_4_b12
            · exact ok_root_9_0_4_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3444)
            · exact ok_root_9_0_4_b14
            · exact ok_root_9_0_4_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3570)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3570)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3570)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3570)
            · exact ok_root_9_0_4_b16
            · exact ok_root_9_0_4_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3570)
            · exact ok_root_9_0_4_b18
            · exact ok_root_9_0_4_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3570)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3570)
            · exact ok_root_9_0_4_b20
            · exact ok_root_9_0_4_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3570)
            · exact ok_root_9_0_4_b22
            · exact ok_root_9_0_4_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3570)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3570)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3570)
            · exact ok_root_9_0_4_b24
            · exact ok_root_9_0_4_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3570)
            · exact ok_root_9_0_4_b26
            · exact ok_root_9_0_4_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3570)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3570)
            · exact ok_root_9_0_4_b28
            · exact ok_root_9_0_4_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3571)
            · exact ok_root_9_0_4_b30
            · exact ok_root_9_0_4_b31

theorem ok_root_9_0_5 : run_root_9_0 T5_5 suffix3571 = some suffix3576 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_5 ([0, 0, 0, 988464953365098798, 1034511584421999834] ++ tail) = some tail from by
      intro tail
      rfl) suffix3576
  | decide +kernel

theorem ok_root_9_0_6 : run_root_9_0 T5_6 suffix3576 = some suffix3576 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3576
  | decide +kernel

theorem ok_root_9_0_7 : run_root_9_0 T5_7 suffix3576 = some suffix3576 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3576
  | decide +kernel

theorem ok_root_9_0_8 : run_root_9_0 T5_8 suffix3576 = some suffix3576 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3576
  | decide +kernel

theorem ok_root_9_0_9 : run_root_9_0 T5_9 suffix3576 = some suffix3576 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3576
  | decide +kernel

theorem ok_root_9_0_10 : run_root_9_0 T5_10 suffix3576 = some suffix3576 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3576
  | decide +kernel

theorem ok_root_9_0_11 : run_root_9_0 T5_11 suffix3576 = some suffix3576 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3576
  | decide +kernel

theorem ok_root_9_0 : run_root_9 T4_0 suffix3173 = some suffix3576 := by
  have h12 : allH [] run_root_9_0 suffix3576 = some suffix3576 := rfl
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

theorem ok_root_9_1 : run_root_9 T4_1 suffix3576 = some suffix3587 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([0, 747418068637328754, 0, 431464103239352326, 2507790381527785478, 0, 17, 198155789469178090, 801401306861269902, 0, 1390669522364445850] ++ tail) = some tail from by
      intro tail
      rfl) suffix3587
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix3587 = some suffix3588 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3588
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix3588 = some suffix3590 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_3 ([5817591741519898, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3590
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix3590 = some suffix3592 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([5, 5712219639247854] ++ tail) = some tail from by
      intro tail
      rfl) suffix3592
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix3592 = some suffix3593 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([6467786091967206] ++ tail) = some tail from by
      intro tail
      rfl) suffix3593
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix3593 = some suffix3594 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([6107223561983290] ++ tail) = some tail from by
      intro tail
      rfl) suffix3594
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix3594 = some suffix3594 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3594
  | decide +kernel

theorem ok_root_9_8 : run_root_9 T4_8 suffix3594 = some suffix3594 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3594
  | decide +kernel

theorem ok_root_9_9 : run_root_9 T4_9 suffix3594 = some suffix3594 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3594
  | decide +kernel

theorem ok_root_9_10 : run_root_9 T4_10 suffix3594 = some suffix3594 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3594
  | decide +kernel

theorem ok_root_9_11 : run_root_9 T4_11 suffix3594 = some suffix3598 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_11 ([0, 0, 2127540452168046842, 2576498318821562402] ++ tail) = some tail from by
      intro tail
      rfl) suffix3598
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix3173 = some suffix3598 := by
  have h12 : allH [] run_root_9 suffix3598 = some suffix3598 := rfl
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

theorem ok_root_10 : run_root T3_10 suffix3598 = some suffix3709 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([0, 493752872024025386, 665056397084837882, 0, 21, 0, 21, 21, 9, 9, 6190374906919782, 21, 0, 1505045304604518474, 0, 21, 9, 2225524462191027506, 1649481421226960386, 1442065527674536934, 21, 21, 21, 21, 21, 23018842861815122, 21, 0, 21, 21, 21, 7583833777490666, 0, 21, 21, 21, 21, 538384308147862458, 6770293916015274, 8177576621673494, 7416419816491370, 21, 21, 21, 21, 21, 21, 8168531932326626, 8107448136268282, 21, 21, 21, 0, 21, 0, 21, 21, 21, 21, 2435, 6468520149283630, 6964030630705118, 124731391979025890, 21, 21, 21, 21, 21, 21, 21, 21, 5756336842917294, 8037499724765426, 97969123740350434, 21, 21, 21, 21, 21, 21, 21, 21, 21, 0, 149801709600765038, 0, 0, 8221625949518010, 8257393200412890, 0, 0, 5686114760357202, 4741033236854122, 0, 6055413156734442, 5765262337386434, 5382761362630226, 5914383765473306, 21, 5, 0, 0, 257319951310778950, 51178163367048586, 5, 5593343035651426, 1261015311650215586, 428517849347126898, 1675346073942841234, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3709
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix3709 = some suffix3725 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([7161818713795034, 7162144640780730, 0, 0, 5057091163188122, 1013317929471084874, 319762698246589766, 2116697874982211414, 0, 0, 1596376541220576074, 0, 1031331808106100610, 2026626741823268922, 2107691388902602946, 2404928844225816762] ++ tail) = some tail from by
      intro tail
      rfl) suffix3725
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_10.v).add T2_7.v) T1_10 T2_7 L3 L4 L5 suffix0 = some suffix3725 := by
  have h12 : allH [] run_root suffix3725 = some suffix3725 := rfl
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


end MUB6Joint.Seed0Native.Slab10_07
