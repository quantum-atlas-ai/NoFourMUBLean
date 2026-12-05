import MUB6Joint.FirstArithmetic.Parts.Slab03_08.Part002

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab03_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_9_6_10_b19_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_10.r.l.v) T1_3.r.r T2_8.l.r T3_9.l.r T4_6.r.l T5_10.r.l suffix2866 = some suffix2867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_10.r.l.v) T1_3.r.r T2_8.l.r T3_9.l.r T4_6.r.l T5_10.r.l ([1125897511509818798] ++ tail) = some tail from by
      intro tail
      rfl) suffix2867
  | decide +kernel

theorem ok_root_9_6_10_b19_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_10.r.r.v) T1_3.r.r T2_8.l.r T3_9.l.r T4_6.r.l T5_10.r.r suffix2867 = some suffix2900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_10.r.r.v) T1_3.r.r T2_8.l.r T3_9.l.r T4_6.r.l T5_10.r.r ([0, 702559284303604610, 1202458396441099122, 1751896953392594462, 2382400291506650734, 17, 17, 1751897292686540086, 2301335962036821350, 17, 17, 1697853757667560694, 2130198892511522054, 17, 17, 17, 17, 441350214536994318, 918731311416376934, 1571550452770881534, 2147834836755226622, 5, 5, 5, 5, 17, 17, 1490687909086142190, 1932040208862789446, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2900
  | decide +kernel

theorem ok_root_9_6_10_b19_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_10.r.l.v) T1_3.r.r T2_8.l.r T3_9.l.r T4_6.r.r T5_10.r.l suffix2900 = some suffix2901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_10.r.l.v) T1_3.r.r T2_8.l.r T3_9.l.r T4_6.r.r T5_10.r.l ([2679488744771895294] ++ tail) = some tail from by
      intro tail
      rfl) suffix2901
  | decide +kernel

theorem ok_root_9_6_10_b19_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_10.r.r.v) T1_3.r.r T2_8.l.r T3_9.l.r T4_6.r.r T5_10.r.r suffix2901 = some suffix2902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_10.r.r.v) T1_3.r.r T2_8.l.r T3_9.l.r T4_6.r.r T5_10.r.r ([3391162146120712014] ++ tail) = some tail from by
      intro tail
      rfl) suffix2902
  | decide +kernel

theorem ok_root_9_6_10_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_9.l.v).add T4_6.r.v).add T5_10.r.v) T1_3.r T2_8.l T3_9.l T4_6.r T5_10.r suffix2349 = some suffix2902 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_3.r T2_8.l T3_9.l T4_6.r T5_10.r suffix2350 = some suffix2902
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2620)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2555)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2469)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2415)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2382)
            · exact ok_root_9_6_10_b19_b0
            · exact ok_root_9_6_10_b19_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2436)
            · exact ok_root_9_6_10_b19_b2
            · exact ok_root_9_6_10_b19_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2525)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2492)
            · exact ok_root_9_6_10_b19_b4
            · exact ok_root_9_6_10_b19_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2526)
            · exact ok_root_9_6_10_b19_b6
            · exact ok_root_9_6_10_b19_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2591)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2589)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2556)
            · exact ok_root_9_6_10_b19_b8
            · exact ok_root_9_6_10_b19_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2590)
            · exact ok_root_9_6_10_b19_b10
            · exact ok_root_9_6_10_b19_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2618)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2592)
            · exact ok_root_9_6_10_b19_b12
            · exact ok_root_9_6_10_b19_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2619)
            · exact ok_root_9_6_10_b19_b14
            · exact ok_root_9_6_10_b19_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2781)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2733)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2685)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2652)
            · exact ok_root_9_6_10_b19_b16
            · exact ok_root_9_6_10_b19_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2701)
            · exact ok_root_9_6_10_b19_b18
            · exact ok_root_9_6_10_b19_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2754)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2734)
            · exact ok_root_9_6_10_b19_b20
            · exact ok_root_9_6_10_b19_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2755)
            · exact ok_root_9_6_10_b19_b22
            · exact ok_root_9_6_10_b19_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2866)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2836)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2803)
            · exact ok_root_9_6_10_b19_b24
            · exact ok_root_9_6_10_b19_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2837)
            · exact ok_root_9_6_10_b19_b26
            · exact ok_root_9_6_10_b19_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2900)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2867)
            · exact ok_root_9_6_10_b19_b28
            · exact ok_root_9_6_10_b19_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2901)
            · exact ok_root_9_6_10_b19_b30
            · exact ok_root_9_6_10_b19_b31

theorem ok_root_9_6_10_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_9.r.v).add T4_6.l.v).add T5_10.l.v) T1_3.r T2_8.l T3_9.r T4_6.l T5_10.l suffix2902 = some suffix2903 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_9.r.v).add T4_6.l.v).add T5_10.l.v) T1_3.r T2_8.l T3_9.r T4_6.l T5_10.l ([827677165939636730] ++ tail) = some tail from by
      intro tail
      rfl) suffix2903
  | decide +kernel

theorem ok_root_9_6_10_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_9.r.v).add T4_6.l.v).add T5_10.r.v) T1_3.r T2_8.l T3_9.r T4_6.l T5_10.r suffix2903 = some suffix2909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_9.r.v).add T4_6.l.v).add T5_10.r.v) T1_3.r T2_8.l T3_9.r T4_6.l T5_10.r ([0, 13, 1841971497611408594, 17, 5, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2909
  | decide +kernel

theorem ok_root_9_6_10_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_9.r.v).add T4_6.r.v).add T5_10.l.v) T1_3.r T2_8.l T3_9.r T4_6.r T5_10.l suffix2909 = some suffix2910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_9.r.v).add T4_6.r.v).add T5_10.l.v) T1_3.r T2_8.l T3_9.r T4_6.r T5_10.l ([1732447691214625722] ++ tail) = some tail from by
      intro tail
      rfl) suffix2910
  | decide +kernel

theorem ok_root_9_6_10_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_9.r.v).add T4_6.r.v).add T5_10.r.v) T1_3.r T2_8.l T3_9.r T4_6.r T5_10.r suffix2910 = some suffix2924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_9.r.v).add T4_6.r.v).add T5_10.r.v) T1_3.r T2_8.l T3_9.r T4_6.r T5_10.r ([0, 2157223959563647274, 3193050564573296610, 3417315545388309330, 4557200226523437914, 2643610585334311170, 3737861264065428338, 5, 5, 5, 5, 1571754235346041966, 2229279033961724858, 3346170808933408246] ++ tail) = some tail from by
      intro tail
      rfl) suffix2924
  | decide +kernel

theorem ok_root_9_6_10_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_9.l.v).add T4_6.l.v).add T5_10.l.v) T1_3.r T2_8.r T3_9.l T4_6.l T5_10.l suffix2924 = some suffix2924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_9.l.v).add T4_6.l.v).add T5_10.l.v) T1_3.r T2_8.r T3_9.l T4_6.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2924
  | decide +kernel

theorem ok_root_9_6_10_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_9.l.v).add T4_6.l.v).add T5_10.r.v) T1_3.r T2_8.r T3_9.l T4_6.l T5_10.r suffix2924 = some suffix2931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_9.l.v).add T4_6.l.v).add T5_10.r.v) T1_3.r T2_8.r T3_9.l T4_6.l T5_10.r ([0, 17, 17, 21, 21, 675536810886646514, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2931
  | decide +kernel

theorem ok_root_9_6_10_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_9.l.v).add T4_6.r.v).add T5_10.l.v) T1_3.r T2_8.r T3_9.l T4_6.r T5_10.l suffix2931 = some suffix2931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_9.l.v).add T4_6.r.v).add T5_10.l.v) T1_3.r T2_8.r T3_9.l T4_6.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2931
  | decide +kernel

theorem ok_root_9_6_10_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_9.l.v).add T4_6.r.v).add T5_10.r.v) T1_3.r T2_8.r T3_9.l T4_6.r T5_10.r suffix2931 = some suffix2942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_9.l.v).add T4_6.r.v).add T5_10.r.v) T1_3.r T2_8.r T3_9.l T4_6.r T5_10.r ([0, 2166227757911050970, 3237863836243438782, 17, 9, 1044831657260666366, 1814946549689978110, 2463341457610231718, 2832214415306714470, 1868990380764204070, 2922831799657811470] ++ tail) = some tail from by
      intro tail
      rfl) suffix2942
  | decide +kernel

theorem ok_root_9_6_10_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_9.r.v).add T4_6.l.v).add T5_10.l.v) T1_3.r T2_8.r T3_9.r T4_6.l T5_10.l suffix2942 = some suffix2942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_9.r.v).add T4_6.l.v).add T5_10.l.v) T1_3.r T2_8.r T3_9.r T4_6.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2942
  | decide +kernel

theorem ok_root_9_6_10_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_9.r.v).add T4_6.l.v).add T5_10.r.v) T1_3.r T2_8.r T3_9.r T4_6.l T5_10.r suffix2942 = some suffix2943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_9.r.v).add T4_6.l.v).add T5_10.r.v) T1_3.r T2_8.r T3_9.r T4_6.l T5_10.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2943
  | decide +kernel

theorem ok_root_9_6_10_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_9.r.v).add T4_6.r.v).add T5_10.l.v) T1_3.r T2_8.r T3_9.r T4_6.r T5_10.l suffix2943 = some suffix2943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_9.r.v).add T4_6.r.v).add T5_10.l.v) T1_3.r T2_8.r T3_9.r T4_6.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2943
  | decide +kernel

theorem ok_root_9_6_10_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_9.r.v).add T4_6.r.v).add T5_10.r.v) T1_3.r T2_8.r T3_9.r T4_6.r T5_10.r suffix2943 = some suffix2944 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_9.r.v).add T4_6.r.v).add T5_10.r.v) T1_3.r T2_8.r T3_9.r T4_6.r T5_10.r ([2715667638206315250] ++ tail) = some tail from by
      intro tail
      rfl) suffix2944
  | decide +kernel

theorem ok_root_9_6_10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_3.v).add T2_8.v).add T3_9.v).add T4_6.v).add T5_10.v) T1_3 T2_8 T3_9 T4_6 T5_10 suffix1962 = some suffix2944 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_3 T2_8 T3_9 T4_6 T5_10 suffix1963 = some suffix2944
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2093)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2091)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2089)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2021)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1964)
            · exact ok_root_9_6_10_b0
            · exact ok_root_9_6_10_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2023)
            · exact ok_root_9_6_10_b2
            · exact ok_root_9_6_10_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2090)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2089)
            · exact ok_root_9_6_10_b4
            · exact ok_root_9_6_10_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2090)
            · exact ok_root_9_6_10_b6
            · exact ok_root_9_6_10_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2093)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2092)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2091)
            · exact ok_root_9_6_10_b8
            · exact ok_root_9_6_10_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2092)
            · exact ok_root_9_6_10_b10
            · exact ok_root_9_6_10_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2093)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2093)
            · exact ok_root_9_6_10_b12
            · exact ok_root_9_6_10_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2093)
            · exact ok_root_9_6_10_b14
            · exact ok_root_9_6_10_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2924)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2902)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2340)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2101)
            · exact ok_root_9_6_10_b16
            · exact ok_root_9_6_10_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2349)
            · exact ok_root_9_6_10_b18
            · exact ok_root_9_6_10_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2909)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2903)
            · exact ok_root_9_6_10_b20
            · exact ok_root_9_6_10_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2910)
            · exact ok_root_9_6_10_b22
            · exact ok_root_9_6_10_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2942)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2931)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2924)
            · exact ok_root_9_6_10_b24
            · exact ok_root_9_6_10_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2931)
            · exact ok_root_9_6_10_b26
            · exact ok_root_9_6_10_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2943)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2942)
            · exact ok_root_9_6_10_b28
            · exact ok_root_9_6_10_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2943)
            · exact ok_root_9_6_10_b30
            · exact ok_root_9_6_10_b31

theorem ok_root_9_6_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_9.l.v).add T4_6.l.v).add T5_11.l.v) T1_3.l T2_8.l T3_9.l T4_6.l T5_11.l suffix2945 = some suffix2951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_9.l.v).add T4_6.l.v).add T5_11.l.v) T1_3.l T2_8.l T3_9.l T4_6.l T5_11.l ([0, 2740777693362208774, 1, 2507808264162271238, 1, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2951
  | decide +kernel

theorem ok_root_9_6_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_9.l.v).add T4_6.l.v).add T5_11.r.v) T1_3.l T2_8.l T3_9.l T4_6.l T5_11.r suffix2951 = some suffix2951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_9.l.v).add T4_6.l.v).add T5_11.r.v) T1_3.l T2_8.l T3_9.l T4_6.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2951
  | decide +kernel

theorem ok_root_9_6_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_9.l.v).add T4_6.r.v).add T5_11.l.v) T1_3.l T2_8.l T3_9.l T4_6.r T5_11.l suffix2951 = some suffix2972 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_9.l.v).add T4_6.r.v).add T5_11.l.v) T1_3.l T2_8.l T3_9.l T4_6.r T5_11.l ([0, 1, 4609621393388196246, 1, 4474839005945225694, 4294659562556719110, 4510954803427868678, 4609681944415249826, 21, 4349393560221802502, 1, 4610148369029989778, 21, 4026074159702246006, 4611488704096837878, 4430658674530699130, 4610749540115793506, 3819023467217765158, 4404517206296322470, 4250682270469474106, 4611031349873149498] ++ tail) = some tail from by
      intro tail
      rfl) suffix2972
  | decide +kernel

theorem ok_root_9_6_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_9.l.v).add T4_6.r.v).add T5_11.r.v) T1_3.l T2_8.l T3_9.l T4_6.r T5_11.r suffix2972 = some suffix2973 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_9.l.v).add T4_6.r.v).add T5_11.r.v) T1_3.l T2_8.l T3_9.l T4_6.r T5_11.r ([4610350482620424446] ++ tail) = some tail from by
      intro tail
      rfl) suffix2973
  | decide +kernel

theorem ok_root_9_6_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_9.r.v).add T4_6.l.v).add T5_11.l.v) T1_3.l T2_8.l T3_9.r T4_6.l T5_11.l suffix2973 = some suffix2974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_9.r.v).add T4_6.l.v).add T5_11.l.v) T1_3.l T2_8.l T3_9.r T4_6.l T5_11.l ([3237585192811757574] ++ tail) = some tail from by
      intro tail
      rfl) suffix2974
  | decide +kernel

theorem ok_root_9_6_11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_9.r.v).add T4_6.l.v).add T5_11.r.v) T1_3.l T2_8.l T3_9.r T4_6.l T5_11.r suffix2974 = some suffix2974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_9.r.v).add T4_6.l.v).add T5_11.r.v) T1_3.l T2_8.l T3_9.r T4_6.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2974
  | decide +kernel

theorem ok_root_9_6_11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_9.r.v).add T4_6.r.v).add T5_11.l.v) T1_3.l T2_8.l T3_9.r T4_6.r T5_11.l suffix2974 = some suffix2975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_9.r.v).add T4_6.r.v).add T5_11.l.v) T1_3.l T2_8.l T3_9.r T4_6.r T5_11.l ([4593502235003437806] ++ tail) = some tail from by
      intro tail
      rfl) suffix2975
  | decide +kernel

theorem ok_root_9_6_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_9.r.v).add T4_6.r.v).add T5_11.r.v) T1_3.l T2_8.l T3_9.r T4_6.r T5_11.r suffix2975 = some suffix2976 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_9.r.v).add T4_6.r.v).add T5_11.r.v) T1_3.l T2_8.l T3_9.r T4_6.r T5_11.r ([4610979720599454054] ++ tail) = some tail from by
      intro tail
      rfl) suffix2976
  | decide +kernel

theorem ok_root_9_6_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_9.l.v).add T4_6.l.v).add T5_11.l.v) T1_3.l T2_8.r T3_9.l T4_6.l T5_11.l suffix2976 = some suffix2977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_9.l.v).add T4_6.l.v).add T5_11.l.v) T1_3.l T2_8.r T3_9.l T4_6.l T5_11.l ([2607581737360220558] ++ tail) = some tail from by
      intro tail
      rfl) suffix2977
  | decide +kernel

theorem ok_root_9_6_11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_9.l.v).add T4_6.l.v).add T5_11.r.v) T1_3.l T2_8.r T3_9.l T4_6.l T5_11.r suffix2977 = some suffix2977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_9.l.v).add T4_6.l.v).add T5_11.r.v) T1_3.l T2_8.r T3_9.l T4_6.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2977
  | decide +kernel

theorem ok_root_9_6_11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_9.l.v).add T4_6.r.v).add T5_11.l.v) T1_3.l T2_8.r T3_9.l T4_6.r T5_11.l suffix2977 = some suffix2978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_9.l.v).add T4_6.r.v).add T5_11.l.v) T1_3.l T2_8.r T3_9.l T4_6.r T5_11.l ([3864084876930164442] ++ tail) = some tail from by
      intro tail
      rfl) suffix2978
  | decide +kernel

theorem ok_root_9_6_11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_9.l.v).add T4_6.r.v).add T5_11.r.v) T1_3.l T2_8.r T3_9.l T4_6.r T5_11.r suffix2978 = some suffix2979 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_9.l.v).add T4_6.r.v).add T5_11.r.v) T1_3.l T2_8.r T3_9.l T4_6.r T5_11.r ([4566645989781464046] ++ tail) = some tail from by
      intro tail
      rfl) suffix2979
  | decide +kernel

theorem ok_root_9_6_11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_9.r.v).add T4_6.l.v).add T5_11.l.v) T1_3.l T2_8.r T3_9.r T4_6.l T5_11.l suffix2979 = some suffix2979 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_9.r.v).add T4_6.l.v).add T5_11.l.v) T1_3.l T2_8.r T3_9.r T4_6.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2979
  | decide +kernel

theorem ok_root_9_6_11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_9.r.v).add T4_6.l.v).add T5_11.r.v) T1_3.l T2_8.r T3_9.r T4_6.l T5_11.r suffix2979 = some suffix2979 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_9.r.v).add T4_6.l.v).add T5_11.r.v) T1_3.l T2_8.r T3_9.r T4_6.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2979
  | decide +kernel

theorem ok_root_9_6_11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_9.r.v).add T4_6.r.v).add T5_11.l.v) T1_3.l T2_8.r T3_9.r T4_6.r T5_11.l suffix2979 = some suffix2980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_9.r.v).add T4_6.r.v).add T5_11.l.v) T1_3.l T2_8.r T3_9.r T4_6.r T5_11.l ([3774013601558062634] ++ tail) = some tail from by
      intro tail
      rfl) suffix2980
  | decide +kernel

theorem ok_root_9_6_11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_9.r.v).add T4_6.r.v).add T5_11.r.v) T1_3.l T2_8.r T3_9.r T4_6.r T5_11.r suffix2980 = some suffix2981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_9.r.v).add T4_6.r.v).add T5_11.r.v) T1_3.l T2_8.r T3_9.r T4_6.r T5_11.r ([4341466914365473742] ++ tail) = some tail from by
      intro tail
      rfl) suffix2981
  | decide +kernel

theorem ok_root_9_6_11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_9.l.v).add T4_6.l.v).add T5_11.l.v) T1_3.r T2_8.l T3_9.l T4_6.l T5_11.l suffix2981 = some suffix3157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_9.l.v).add T4_6.l.v).add T5_11.l.v) T1_3.r T2_8.l T3_9.l T4_6.l T5_11.l ([0, 1264160254541766662, 0, 1, 871, 1, 1, 919, 1, 1, 1, 911, 1, 1, 1714999662809448454, 1, 655577090310717446, 1, 871, 3370814634546208886, 556867454347206830, 1, 919, 2867071870216802310, 26255924148748294, 1, 911, 911, 8443990145671358, 1, 919, 2022114251309891654, 3327084298520674310, 1, 0, 1, 2065572769749434374, 1, 1, 17, 1, 17, 629180134797386046, 1309535940074909854, 2570371332898549766, 5, 17, 891711805050913446, 1841970678179406206, 17, 17, 1, 504401554802163886, 0, 17, 1, 1481682689096822798, 1, 17, 17, 17, 17, 17, 17, 17, 8900613293744574, 1, 911, 2206760547635081342, 17, 17, 911, 17, 17, 17, 17, 17, 17, 17, 17, 2706659886717764358, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 152760162670097546, 0, 673502677904840138, 9, 927, 2740230963530594314, 232616571208791394, 1533839057161820258, 2380392066355042234, 7994475507926434, 584560317590901834, 911, 911, 8205800456533434, 8724667703792574, 919, 1697247452878346178, 9, 1839608035438238626, 9, 5, 9, 7831250056460706, 9, 1255063269761096806, 1993477265974893482, 8047028835940666, 9, 1052683250805250962, 1714527291620465402, 2832461284258092578, 0, 5, 5, 8417078286267818, 558295260095060018, 1544283893002147714, 5, 5, 5, 5, 2625208654353143642, 252199194458244802, 1125897024111183202, 0, 8583374819632682, 216170766882096322, 911, 1855479455654765046, 17, 17, 911, 1355580561440004122, 17, 17, 972774506460080434, 1526716792684808354, 17, 17, 17, 17, 8354290369124706, 8793640457746730, 450259726190517686, 1418216514430966950, 8451330621094162, 8846871846238410, 315249202693184638, 1143647196231506874, 8741068788214098, 207162923193211138, 693550939416501294, 1247493169848540138, 17, 17, 585465076472765290, 1062846224858340138, 2157220225933506642, 17, 1513207673620419758, 2184242501891184778] ++ tail) = some tail from by
      intro tail
      rfl) suffix3157
  | decide +kernel

theorem ok_root_9_6_11_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_9.l.v).add T4_6.l.v).add T5_11.r.v) T1_3.r T2_8.l T3_9.l T4_6.l T5_11.r suffix3157 = some suffix3158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_9.l.v).add T4_6.l.v).add T5_11.r.v) T1_3.r T2_8.l T3_9.l T4_6.l T5_11.r ([3247091679878918406] ++ tail) = some tail from by
      intro tail
      rfl) suffix3158
  | decide +kernel

theorem ok_root_9_6_11_b18_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_3.r.l T2_8.l.l T3_9.l.l T4_6.r.l T5_11.l.l suffix3159 = some suffix3192 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_3.r.l T2_8.l.l T3_9.l.l T4_6.r.l T5_11.l.l ([0, 871, 4609215941969371406, 887, 21, 887, 4510568196643905542, 887, 21, 915, 4502619847664889862, 915, 4609997646477149666, 919, 4043631523133038598, 887, 4610376092994577770, 871, 4609738907759362094, 871, 4608880518268086594, 887, 4609435325671470498, 887, 4609170969659001122, 871, 871, 871, 871, 919, 4449402507479594354, 887, 4493097098418653618] ++ tail) = some tail from by
      intro tail
      rfl) suffix3192
  | decide +kernel

theorem ok_root_9_6_11_b18_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_3.r.l T2_8.l.l T3_9.l.l T4_6.r.l T5_11.l.r suffix3192 = some suffix3193 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_3.r.l T2_8.l.l T3_9.l.l T4_6.r.l T5_11.l.r ([4610463694568514698] ++ tail) = some tail from by
      intro tail
      rfl) suffix3193
  | decide +kernel

theorem ok_root_9_6_11_b18_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_3.r.l T2_8.l.l T3_9.l.l T4_6.r.r T5_11.l.l suffix3193 = some suffix3224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_3.r.l T2_8.l.l T3_9.l.l T4_6.r.r T5_11.l.l ([0, 21, 21, 21, 21, 21, 21, 4609751295361214666, 21, 21, 21, 4610076896613623970, 21, 21, 21, 4608783700662397754, 21, 21, 21, 4609047712201132874, 21, 21, 21, 4375387781335829418, 4429351812287130314, 4492279061440875550, 21, 4465802821326261242, 4528694886753864442, 4573590145195330654, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3224
  | decide +kernel

theorem ok_root_9_6_11_b18_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_3.r.l T2_8.l.l T3_9.l.l T4_6.r.r T5_11.l.r suffix3224 = some suffix3225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_3.r.l T2_8.l.l T3_9.l.l T4_6.r.r T5_11.l.r ([4609944578497800322] ++ tail) = some tail from by
      intro tail
      rfl) suffix3225
  | decide +kernel

theorem ok_root_9_6_11_b18_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_3.r.l T2_8.l.l T3_9.l.r T4_6.r.l T5_11.l.l suffix3225 = some suffix3257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_3.r.l T2_8.l.l T3_9.l.r T4_6.r.l T5_11.l.l ([0, 4169509679657299974, 4240748429558243334, 4610206712841560834, 21, 3426064107338121222, 4610140020124664930, 21, 2958863357805371430, 3782748646721011718, 4349955178181682434, 4610758963324085498, 2832762748711133454, 17, 4133985066984342778, 4611111043066578090, 887, 4492931550194701570, 887, 4609496631149852922, 5, 5, 5, 5, 919, 3737984303951934834, 887, 4610687753666861474, 2472474058051851890, 3382200521623926170, 4233379875312212610, 4611119019712878954] ++ tail) = some tail from by
      intro tail
      rfl) suffix3257
  | decide +kernel

theorem ok_root_9_6_11_b18_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_3.r.l T2_8.l.l T3_9.l.r T4_6.r.l T5_11.l.r suffix3257 = some suffix3258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_3.r.l T2_8.l.l T3_9.l.r T4_6.r.l T5_11.l.r ([4611172200593716450] ++ tail) = some tail from by
      intro tail
      rfl) suffix3258
  | decide +kernel

theorem ok_root_9_6_11_b18_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_3.r.l T2_8.l.l T3_9.l.r T4_6.r.r T5_11.l.l suffix3258 = some suffix3287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_3.r.l T2_8.l.l T3_9.l.r T4_6.r.r T5_11.l.l ([0, 21, 21, 21, 21, 21, 21, 4610402523652589682, 21, 21, 21, 4610688576896428106, 21, 21, 21, 4609338137780345666, 21, 21, 21, 21, 21, 4610313841951206462, 4610050002504600338, 4609874088907025542, 21, 4610652671748922406, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3287
  | decide +kernel

theorem ok_root_9_6_11_b18_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_3.r.l T2_8.l.l T3_9.l.r T4_6.r.r T5_11.l.r suffix3287 = some suffix3288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_3.r.l T2_8.l.l T3_9.l.r T4_6.r.r T5_11.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3288
  | decide +kernel

theorem ok_root_9_6_11_b18_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_3.r.l T2_8.l.r T3_9.l.l T4_6.r.l T5_11.l.l suffix3288 = some suffix3321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_3.r.l T2_8.l.r T3_9.l.l T4_6.r.l T5_11.l.l ([0, 2814746803754537798, 3620890471619031614, 3890613489641670418, 4358802746823722610, 2490488128933888918, 3193049112692720310, 3566548311553541842, 4440465751314982370, 2382401179522995594, 17, 3246933106131609602, 3764872953501427562, 17, 17, 3030866246501083074, 3530818117966661434, 911, 911, 907, 3781809831961086426, 911, 911, 915, 3800277229034490346, 2220270962231044290, 2787724017252190250, 3120611916802878186, 3381477647952488978, 17, 17, 2949853560329751258, 3336890252175288874] ++ tail) = some tail from by
      intro tail
      rfl) suffix3321
  | decide +kernel

theorem ok_root_9_6_11_b18_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_3.r.l T2_8.l.r T3_9.l.l T4_6.r.l T5_11.l.r suffix3321 = some suffix3322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_3.r.l T2_8.l.r T3_9.l.l T4_6.r.l T5_11.l.r ([3647497889885357914] ++ tail) = some tail from by
      intro tail
      rfl) suffix3322
  | decide +kernel

theorem ok_root_9_6_11_b18_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_3.r.l T2_8.l.r T3_9.l.l T4_6.r.r T5_11.l.l suffix3322 = some suffix3355 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_3.r.l T2_8.l.r T3_9.l.l T4_6.r.r T5_11.l.l ([0, 4367431713793141106, 4403218618799089858, 4484107489887349386, 21, 4241621444253411650, 4520668450584389810, 9, 21, 3818502758268070370, 13, 9, 13, 9, 3998725882622994746, 9, 9, 3862637130431777690, 3970565192099457746, 4051498043719977986, 4105435686375418706, 3890006173664652250, 4015873867097279226, 4087773131196591158, 4150673992671030146, 3493803755623746458, 13, 3718653883554221050, 13, 3476132404515490778, 3637998108654062354, 9, 3817794648129014666] ++ tail) = some tail from by
      intro tail
      rfl) suffix3355
  | decide +kernel

theorem ok_root_9_6_11_b18_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_3.r.l T2_8.l.r T3_9.l.l T4_6.r.r T5_11.l.r suffix3355 = some suffix3356 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_3.r.l T2_8.l.r T3_9.l.l T4_6.r.r T5_11.l.r ([3908046960977480114] ++ tail) = some tail from by
      intro tail
      rfl) suffix3356
  | decide +kernel

theorem ok_root_9_6_11_b18_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_3.r.l T2_8.l.r T3_9.l.r T4_6.r.l T5_11.l.l suffix3356 = some suffix3387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_3.r.l T2_8.l.r T3_9.l.r T4_6.r.l T5_11.l.l ([0, 17, 17, 3373034621546997410, 4107279067754415570, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 919, 2742688927442347770, 3310141745359473306, 3872888976651487730, 17, 17, 3129998224154503698, 3746990857884207530, 17, 17, 17, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3387
  | decide +kernel

theorem ok_root_9_6_11_b18_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_3.r.l T2_8.l.r T3_9.l.r T4_6.r.l T5_11.l.r suffix3387 = some suffix3388 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_3.r.l T2_8.l.r T3_9.l.r T4_6.r.l T5_11.l.r ([3647911726870095706] ++ tail) = some tail from by
      intro tail
      rfl) suffix3388
  | decide +kernel

theorem ok_root_9_6_11_b18_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_3.r.l T2_8.l.r T3_9.l.r T4_6.r.r T5_11.l.l suffix3388 = some suffix3389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_3.r.l T2_8.l.r T3_9.l.r T4_6.r.r T5_11.l.l ([4224134562761141050] ++ tail) = some tail from by
      intro tail
      rfl) suffix3389
  | decide +kernel

theorem ok_root_9_6_11_b18_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_3.r.l T2_8.l.r T3_9.l.r T4_6.r.r T5_11.l.r suffix3389 = some suffix3390 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_3.r.l T2_8.l.r T3_9.l.r T4_6.r.r T5_11.l.r ([4169748320271788506] ++ tail) = some tail from by
      intro tail
      rfl) suffix3390
  | decide +kernel

theorem ok_root_9_6_11_b18_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_3.r.r T2_8.l.l T3_9.l.l T4_6.r.l T5_11.l.l suffix3390 = some suffix3423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_3.r.r T2_8.l.l T3_9.l.l T4_6.r.l T5_11.l.l ([0, 871, 4257511581782383474, 4428524980925742590, 4545680143863643238, 919, 3627527358925249178, 4149742003715841470, 4609020887067376846, 871, 871, 871, 3925027819621518342, 919, 919, 907, 3943385265733278838, 2884160767446228350, 3397474024438111470, 3825148373267128126, 4167368979444276814, 5, 5, 5, 5, 2551764598092996278, 3164104244601036278, 3407113862867508966, 3645690293942599078, 2200792317210664334, 2759080006440197366, 3236346667552743254, 3609969360229252686] ++ tail) = some tail from by
      intro tail
      rfl) suffix3423
  | decide +kernel

theorem ok_root_9_6_11_b18_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_3.r.r T2_8.l.l T3_9.l.l T4_6.r.l T5_11.l.r suffix3423 = some suffix3440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_3.r.r T2_8.l.l T3_9.l.l T4_6.r.l T5_11.l.r ([0, 4608915257384196682, 21, 4176974880153016802, 21, 3844244501892487714, 3997358093096638794, 4042086225636641570, 21, 3862751481707067986, 4060777923853384018, 4096402100031642466, 21, 3510793411936640158, 3798777496909626542, 3236382092967287902, 3808030986818911526] ++ tail) = some tail from by
      intro tail
      rfl) suffix3440
  | decide +kernel

theorem ok_root_9_6_11_b18_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_3.r.r T2_8.l.l T3_9.l.l T4_6.r.r T5_11.l.l suffix3440 = some suffix3471 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_3.r.r T2_8.l.l T3_9.l.l T4_6.r.r T5_11.l.l ([0, 4545627366777249206, 21, 21, 21, 4608932882592218678, 21, 21, 21, 3987955068691492150, 4095962295053864014, 4167940723961056566, 21, 4015258141356596654, 4141226989687143590, 4204180627128421774, 21, 4212378586931699454, 4311457778750815718, 4365465789580156558, 5, 5, 5, 3744681524403699278, 3879710348454837614, 3960722364912651774, 4032718386383392078, 3735929411829456614, 3897935853196525022, 3978930277426413166, 4068914309135981990] ++ tail) = some tail from by
      intro tail
      rfl) suffix3471
  | decide +kernel

theorem ok_root_9_6_11_b18_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_3.r.r T2_8.l.l T3_9.l.l T4_6.r.r T5_11.l.r suffix3471 = some suffix3472 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_3.r.r T2_8.l.l T3_9.l.l T4_6.r.r T5_11.l.r ([4078590011343117090] ++ tail) = some tail from by
      intro tail
      rfl) suffix3472
  | decide +kernel

theorem ok_root_9_6_11_b18_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_3.r.r T2_8.l.l T3_9.l.r T4_6.r.l T5_11.l.l suffix3472 = some suffix3489 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_3.r.r T2_8.l.l T3_9.l.r T4_6.r.l T5_11.l.l ([0, 5, 5, 5, 5, 919, 2957964299164719786, 919, 4024881067524775150, 5, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3489
  | decide +kernel

theorem ok_root_9_6_11_b18_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_3.r.r T2_8.l.l T3_9.l.r T4_6.r.l T5_11.l.r suffix3489 = some suffix3490 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_3.r.r T2_8.l.l T3_9.l.r T4_6.r.l T5_11.l.r ([3620230586418862562] ++ tail) = some tail from by
      intro tail
      rfl) suffix3490
  | decide +kernel

theorem ok_root_9_6_11_b18_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_3.r.r T2_8.l.l T3_9.l.r T4_6.r.r T5_11.l.l suffix3490 = some suffix3491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_3.r.r T2_8.l.l T3_9.l.r T4_6.r.r T5_11.l.l ([4250373472758275414] ++ tail) = some tail from by
      intro tail
      rfl) suffix3491
  | decide +kernel

theorem ok_root_9_6_11_b18_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_3.r.r T2_8.l.l T3_9.l.r T4_6.r.r T5_11.l.r suffix3491 = some suffix3492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_3.r.r T2_8.l.l T3_9.l.r T4_6.r.r T5_11.l.r ([4331350142214257594] ++ tail) = some tail from by
      intro tail
      rfl) suffix3492
  | decide +kernel

theorem ok_root_9_6_11_b18_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_3.r.r T2_8.l.r T3_9.l.l T4_6.r.l T5_11.l.l suffix3492 = some suffix3525 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_3.r.r T2_8.l.r T3_9.l.l T4_6.r.l T5_11.l.l ([0, 907, 911, 907, 3475274786858740690, 911, 911, 907, 3435111826018364454, 2040126393711922178, 2589204754095180562, 2895009723753024654, 3155963415669361586, 1796932632267131714, 2319349716780133106, 2751369524515564806, 3075268058149186562, 2165382605061865222, 2723463921045937502, 3011412821667601966, 3272436882202393902, 1760525243769691886, 2435809731994983974, 2858708248729968374, 3191706340435811774, 1895685596296142390, 2417698532934810854, 2741632250252815798, 13, 1562745082938580470, 2112069484742786462, 2570908880700587606, 2885870583714651478] ++ tail) = some tail from by
      intro tail
      rfl) suffix3525
  | decide +kernel

theorem ok_root_9_6_11_b18_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_3.r.r T2_8.l.r T3_9.l.l T4_6.r.l T5_11.l.r suffix3525 = some suffix3558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_3.r.r T2_8.l.r T3_9.l.l T4_6.r.l T5_11.l.r ([0, 3326999047219423778, 13, 13, 13, 3237459218257500746, 3511914912828815722, 3628573096116652866, 3763584328032012946, 2958174468299065906, 13, 13, 13, 2805588642525096530, 17, 3291212142054124346, 13, 3074542381858249782, 13, 13, 13, 2930888988732660934, 3236935851292654514, 3407711996857793734, 13, 13, 13, 13, 13, 2580048021920898150, 2895062501409217410, 3110861449209089158, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3558
  | decide +kernel

theorem ok_root_9_6_11_b18_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_3.r.r T2_8.l.r T3_9.l.l T4_6.r.r T5_11.l.l suffix3558 = some suffix3591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_3.r.r T2_8.l.r T3_9.l.l T4_6.r.r T5_11.l.l ([0, 3592201251075878110, 3718170099423112222, 3808145334695660774, 13, 3565469924272090438, 3727414793105345638, 3817372436175105334, 3907312487503383686, 3299880691400600742, 13, 13, 13, 3255130568015719678, 3426069441980918846, 3529511495704030462, 3628441154109369446, 3416420128555904462, 13, 3645918991455874454, 13, 3362649611852152398, 3538122871678098806, 3646112505451818486, 3745077348162186574, 3164605577239547254, 13, 13, 13, 3092811865908178398, 3272771133200583974, 3389750374076525982, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3591
  | decide +kernel

theorem ok_root_9_6_11_b18_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_3.r.r T2_8.l.r T3_9.l.l T4_6.r.r T5_11.l.r suffix3591 = some suffix3592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_3.r.r T2_8.l.r T3_9.l.l T4_6.r.r T5_11.l.r ([3453099836249025354] ++ tail) = some tail from by
      intro tail
      rfl) suffix3592
  | decide +kernel

theorem ok_root_9_6_11_b18_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_3.r.r T2_8.l.r T3_9.l.r T4_6.r.l T5_11.l.l suffix3592 = some suffix3625 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_3.r.r T2_8.l.r T3_9.l.r T4_6.r.l T5_11.l.l ([0, 1805940239912115010, 2472472422356900586, 3048721449348562430, 3426540033242021006, 17, 17, 2913824961787714934, 3476589802361773294, 17, 17, 2607579989298810118, 3012648671756045398, 17, 17, 17, 17, 1589485798867082702, 2192730328164998438, 2724066512900988830, 3129047371749727830, 5, 5, 5, 5, 17, 17, 2409271875206676238, 2787187216005897686, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3625
  | decide +kernel


end MUB6Joint.Seed0Native.Slab03_08
