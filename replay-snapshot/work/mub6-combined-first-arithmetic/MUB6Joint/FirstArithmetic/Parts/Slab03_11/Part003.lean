import MUB6Joint.FirstArithmetic.Parts.Slab03_11.Part002

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab03_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_2_5_0_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.l.v).add T4_5.r.v).add T5_0.r.v) T1_3.r T2_11.r T3_2.l T4_5.r T5_0.r suffix2587 = some suffix2587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.l.v).add T4_5.r.v).add T5_0.r.v) T1_3.r T2_11.r T3_2.l T4_5.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2587
  | decide +kernel

theorem ok_root_2_5_0_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.r.v).add T4_5.l.v).add T5_0.l.v) T1_3.r T2_11.r T3_2.r T4_5.l T5_0.l suffix2587 = some suffix2594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.r.v).add T4_5.l.v).add T5_0.l.v) T1_3.r T2_11.r T3_2.r T4_5.l T5_0.l ([0, 4105746313029620046, 3943405585399026802, 4268148286105866246, 3844414019989410806, 4565323962728321382, 4276864990826206298] ++ tail) = some tail from by
      intro tail
      rfl) suffix2594
  | decide +kernel

theorem ok_root_2_5_0_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.r.v).add T4_5.l.v).add T5_0.r.v) T1_3.r T2_11.r T3_2.r T4_5.l T5_0.r suffix2594 = some suffix2595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.r.v).add T4_5.l.v).add T5_0.r.v) T1_3.r T2_11.r T3_2.r T4_5.l T5_0.r ([4312137186339198890] ++ tail) = some tail from by
      intro tail
      rfl) suffix2595
  | decide +kernel

theorem ok_root_2_5_0_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.r.v).add T4_5.r.v).add T5_0.l.v) T1_3.r T2_11.r T3_2.r T4_5.r T5_0.l suffix2595 = some suffix2596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.r.v).add T4_5.r.v).add T5_0.l.v) T1_3.r T2_11.r T3_2.r T4_5.r T5_0.l ([4610236461437121118] ++ tail) = some tail from by
      intro tail
      rfl) suffix2596
  | decide +kernel

theorem ok_root_2_5_0_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.r.v).add T4_5.r.v).add T5_0.r.v) T1_3.r T2_11.r T3_2.r T4_5.r T5_0.r suffix2596 = some suffix2596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.r.v).add T4_5.r.v).add T5_0.r.v) T1_3.r T2_11.r T3_2.r T4_5.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2596
  | decide +kernel

theorem ok_root_2_5_0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_3.v).add T2_11.v).add T3_2.v).add T4_5.v).add T5_0.v) T1_3 T2_11 T3_2 T4_5 T5_0 suffix2268 = some suffix2596 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_3 T2_11 T3_2 T4_5 T5_0 suffix2269 = some suffix2596
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2586)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2334)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2270)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2270)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2270)
            · exact ok_root_2_5_0_b0
            · exact ok_root_2_5_0_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2270)
            · exact ok_root_2_5_0_b2
            · exact ok_root_2_5_0_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2334)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2331)
            · exact ok_root_2_5_0_b4
            · exact ok_root_2_5_0_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2334)
            · exact ok_root_2_5_0_b6
            · exact ok_root_2_5_0_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2335)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2335)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2335)
            · exact ok_root_2_5_0_b8
            · exact ok_root_2_5_0_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2335)
            · exact ok_root_2_5_0_b10
            · exact ok_root_2_5_0_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2584)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2577)
            · exact ok_root_2_5_0_b12
            · exact ok_root_2_5_0_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2585)
            · exact ok_root_2_5_0_b14
            · exact ok_root_2_5_0_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2587)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2586)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2586)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2586)
            · exact ok_root_2_5_0_b16
            · exact ok_root_2_5_0_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2586)
            · exact ok_root_2_5_0_b18
            · exact ok_root_2_5_0_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2587)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2587)
            · exact ok_root_2_5_0_b20
            · exact ok_root_2_5_0_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2587)
            · exact ok_root_2_5_0_b22
            · exact ok_root_2_5_0_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2587)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2587)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2587)
            · exact ok_root_2_5_0_b24
            · exact ok_root_2_5_0_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2587)
            · exact ok_root_2_5_0_b26
            · exact ok_root_2_5_0_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2595)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2594)
            · exact ok_root_2_5_0_b28
            · exact ok_root_2_5_0_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2596)
            · exact ok_root_2_5_0_b30
            · exact ok_root_2_5_0_b31

theorem ok_root_2_5_1 : run_root_2_5 T5_1 suffix2596 = some suffix2597 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2597
  | decide +kernel

theorem ok_root_2_5_2 : run_root_2_5 T5_2 suffix2597 = some suffix2597 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2597
  | decide +kernel

theorem ok_root_2_5_3 : run_root_2_5 T5_3 suffix2597 = some suffix2597 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2597
  | decide +kernel

theorem ok_root_2_5_4 : run_root_2_5 T5_4 suffix2597 = some suffix2597 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2597
  | decide +kernel

theorem ok_root_2_5_5 : run_root_2_5 T5_5 suffix2597 = some suffix2597 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2597
  | decide +kernel

theorem ok_root_2_5_6 : run_root_2_5 T5_6 suffix2597 = some suffix2597 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2597
  | decide +kernel

theorem ok_root_2_5_7 : run_root_2_5 T5_7 suffix2597 = some suffix2597 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2597
  | decide +kernel

theorem ok_root_2_5_8 : run_root_2_5 T5_8 suffix2597 = some suffix2597 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2597
  | decide +kernel

theorem ok_root_2_5_9 : run_root_2_5 T5_9 suffix2597 = some suffix2597 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2597
  | decide +kernel

theorem ok_root_2_5_10 : run_root_2_5 T5_10 suffix2597 = some suffix2598 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_10 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2598
  | decide +kernel

theorem ok_root_2_5_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.l.v).add T4_5.l.v).add T5_11.l.v) T1_3.l T2_11.l T3_2.l T4_5.l T5_11.l suffix2599 = some suffix2600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.l.v).add T4_5.l.v).add T5_11.l.v) T1_3.l T2_11.l T3_2.l T4_5.l T5_11.l ([2013010456832761862] ++ tail) = some tail from by
      intro tail
      rfl) suffix2600
  | decide +kernel

theorem ok_root_2_5_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.l.v).add T4_5.l.v).add T5_11.r.v) T1_3.l T2_11.l T3_2.l T4_5.l T5_11.r suffix2600 = some suffix2603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.l.v).add T4_5.l.v).add T5_11.r.v) T1_3.l T2_11.l T3_2.l T4_5.l T5_11.r ([0, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2603
  | decide +kernel

theorem ok_root_2_5_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.l.v).add T4_5.r.v).add T5_11.l.v) T1_3.l T2_11.l T3_2.l T4_5.r T5_11.l suffix2603 = some suffix2603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.l.v).add T4_5.r.v).add T5_11.l.v) T1_3.l T2_11.l T3_2.l T4_5.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2603
  | decide +kernel

theorem ok_root_2_5_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.l.v).add T4_5.r.v).add T5_11.r.v) T1_3.l T2_11.l T3_2.l T4_5.r T5_11.r suffix2603 = some suffix2603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.l.v).add T4_5.r.v).add T5_11.r.v) T1_3.l T2_11.l T3_2.l T4_5.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2603
  | decide +kernel

theorem ok_root_2_5_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.r.v).add T4_5.l.v).add T5_11.l.v) T1_3.l T2_11.l T3_2.r T4_5.l T5_11.l suffix2603 = some suffix2605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.r.v).add T4_5.l.v).add T5_11.l.v) T1_3.l T2_11.l T3_2.r T4_5.l T5_11.l ([0, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2605
  | decide +kernel

theorem ok_root_2_5_11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.r.v).add T4_5.l.v).add T5_11.r.v) T1_3.l T2_11.l T3_2.r T4_5.l T5_11.r suffix2605 = some suffix2639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.r.v).add T4_5.l.v).add T5_11.r.v) T1_3.l T2_11.l T3_2.r T4_5.l T5_11.r ([0, 3183128220118040582, 3800587895843422214, 3979354821280481286, 3336812767471755270, 3927136255990284750, 3637309081450471430, 0, 4610025087073935422, 4610209942025691582, 4609180430878617670, 4609312483573789070, 4610086140252168454, 4610323810357969598, 4610306158290100502, 21, 4609091950542672126, 4609259213337743990, 4609602278145536246, 21, 1, 4376164229550456838, 4375345918609129478, 4105815933201793030, 4493473092363657222, 1, 4592648834745696262, 4150051219234668550, 4483423213193650182, 1, 4403479328586121222, 1, 3647271910465564678, 3727346843216527366] ++ tail) = some tail from by
      intro tail
      rfl) suffix2639
  | decide +kernel

theorem ok_root_2_5_11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.r.v).add T4_5.r.v).add T5_11.l.v) T1_3.l T2_11.l T3_2.r T4_5.r T5_11.l suffix2639 = some suffix2639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.r.v).add T4_5.r.v).add T5_11.l.v) T1_3.l T2_11.l T3_2.r T4_5.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2639
  | decide +kernel

theorem ok_root_2_5_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.r.v).add T4_5.r.v).add T5_11.r.v) T1_3.l T2_11.l T3_2.r T4_5.r T5_11.r suffix2639 = some suffix2639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.r.v).add T4_5.r.v).add T5_11.r.v) T1_3.l T2_11.l T3_2.r T4_5.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2639
  | decide +kernel

theorem ok_root_2_5_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.l.v).add T4_5.l.v).add T5_11.l.v) T1_3.l T2_11.r T3_2.l T4_5.l T5_11.l suffix2639 = some suffix2642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.l.v).add T4_5.l.v).add T5_11.l.v) T1_3.l T2_11.r T3_2.l T4_5.l T5_11.l ([0, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2642
  | decide +kernel

theorem ok_root_2_5_11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.l.v).add T4_5.l.v).add T5_11.r.v) T1_3.l T2_11.r T3_2.l T4_5.l T5_11.r suffix2642 = some suffix2653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.l.v).add T4_5.l.v).add T5_11.r.v) T1_3.l T2_11.r T3_2.l T4_5.l T5_11.r ([0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2653
  | decide +kernel

theorem ok_root_2_5_11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.l.v).add T4_5.r.v).add T5_11.l.v) T1_3.l T2_11.r T3_2.l T4_5.r T5_11.l suffix2653 = some suffix2653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.l.v).add T4_5.r.v).add T5_11.l.v) T1_3.l T2_11.r T3_2.l T4_5.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2653
  | decide +kernel

theorem ok_root_2_5_11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.l.v).add T4_5.r.v).add T5_11.r.v) T1_3.l T2_11.r T3_2.l T4_5.r T5_11.r suffix2653 = some suffix2653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.l.v).add T4_5.r.v).add T5_11.r.v) T1_3.l T2_11.r T3_2.l T4_5.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2653
  | decide +kernel

theorem ok_root_2_5_11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.r.v).add T4_5.l.v).add T5_11.l.v) T1_3.l T2_11.r T3_2.r T4_5.l T5_11.l suffix2653 = some suffix2659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.r.v).add T4_5.l.v).add T5_11.l.v) T1_3.l T2_11.r T3_2.r T4_5.l T5_11.l ([0, 3066762821521170438, 3443908495880544262, 2985389581183902702, 13, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2659
  | decide +kernel

theorem ok_root_2_5_11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.r.v).add T4_5.l.v).add T5_11.r.v) T1_3.l T2_11.r T3_2.r T4_5.l T5_11.r suffix2659 = some suffix2895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.r.v).add T4_5.l.v).add T5_11.r.v) T1_3.l T2_11.r T3_2.r T4_5.l T5_11.r ([0, 0, 17, 17, 17, 17, 4124387487771361286, 4611330194608390190, 17, 4611022717664772302, 17, 17, 17, 17, 3890199689117295070, 4016617137562338150, 17, 17, 17, 17, 17, 3547822389605687302, 3782370312811364358, 1, 17, 17, 17, 17, 3809857597160562694, 1, 17, 0, 17, 17, 17, 17, 4611629510228624014, 4296430763430831442, 4611198767941943910, 4611436416602285054, 17, 17, 17, 17, 4224336873610159418, 3918127901338634162, 4611312533278811070, 4611594188132058482, 17, 17, 17, 17, 4161314958972411910, 3936144013799477974, 17, 17, 17, 17, 17, 17, 3737985012638421606, 3539826946408355066, 17, 17, 4332458887771906078, 4467567013461074694, 4088089852957253638, 0, 711, 711, 4610340848933872150, 4610534491422270334, 4608968066925564422, 679, 4609557799690768862, 4609689843812786990, 707, 711, 4610375423697404750, 4610591073560421594, 3861388086901601530, 711, 13, 4528589333857272970, 4169041863642103814, 711, 4412359293830070278, 4610786035152847046, 4222055599055601670, 995, 1, 4609919354323476622, 995, 711, 4610706265421652014, 4610908751234998750, 4348050076064006150, 995, 4600788404838924294, 4609918895080612222, 4349373732442472454, 4610635235403563534, 0, 17, 17, 17, 17, 13, 13, 13, 13, 17, 17, 17, 13, 13, 13, 17, 17, 17, 17, 3620890508656406982, 17, 17, 17, 17, 17, 17, 3463263809492489266, 17, 0, 17, 17, 17, 17, 3512178794982713346, 3638904140883585554, 13, 4494491278135420730, 17, 17, 17, 17, 13, 13, 13, 13, 17, 17, 17, 17, 3418229001578427578, 3238076640776951570, 17, 17, 17, 5, 17, 17, 3147801518816630554, 2913368643985217762, 17, 17, 4097787484473844670, 4395174593041745314, 3484361152129869010, 0, 13, 2989132318487488946, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 4133473235344835062, 4215127675519374514, 4610776041879535982, 4611022546787435334, 3897584011066999454, 4104951903922299946, 4609750997016215838, 4609900710625116870, 3353888705135654426, 3381363524667185250, 13, 4584035506841384234, 13, 13, 13, 13, 4132993847273792310, 4322171419583325418, 3381602809388470278, 4026075055766114486, 17, 3511305418973962246, 0, 3619621203508256774, 3881168897504464902, 4142368509979328518, 1, 3925232539456217094, 1, 3547778976813240326, 3800464675859075150, 3962101036530147334, 4277731396779134982, 3636905011802865670, 3898281130680401926, 1, 4231811093004591110, 3511786257032654854, 1, 3237004875712155654, 3273218635321053422, 17, 1, 3461635058573070342, 1, 4205123472014614534, 3801034833669443710, 3674292375229830298, 17, 17, 3907938025938612230, 4610609450292637982, 4205061341575577606, 4610490788001812766] ++ tail) = some tail from by
      intro tail
      rfl) suffix2895
  | decide +kernel

theorem ok_root_2_5_11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.r.v).add T4_5.r.v).add T5_11.l.v) T1_3.l T2_11.r T3_2.r T4_5.r T5_11.l suffix2895 = some suffix2895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.r.v).add T4_5.r.v).add T5_11.l.v) T1_3.l T2_11.r T3_2.r T4_5.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2895
  | decide +kernel

theorem ok_root_2_5_11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.r.v).add T4_5.r.v).add T5_11.r.v) T1_3.l T2_11.r T3_2.r T4_5.r T5_11.r suffix2895 = some suffix2896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.r.v).add T4_5.r.v).add T5_11.r.v) T1_3.l T2_11.r T3_2.r T4_5.r T5_11.r ([4610705819382055294] ++ tail) = some tail from by
      intro tail
      rfl) suffix2896
  | decide +kernel

theorem ok_root_2_5_11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_2.l.v).add T4_5.l.v).add T5_11.l.v) T1_3.r T2_11.l T3_2.l T4_5.l T5_11.l suffix2896 = some suffix2896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_2.l.v).add T4_5.l.v).add T5_11.l.v) T1_3.r T2_11.l T3_2.l T4_5.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2896
  | decide +kernel

theorem ok_root_2_5_11_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_2.l.v).add T4_5.l.v).add T5_11.r.v) T1_3.r T2_11.l T3_2.l T4_5.l T5_11.r suffix2896 = some suffix2896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_2.l.v).add T4_5.l.v).add T5_11.r.v) T1_3.r T2_11.l T3_2.l T4_5.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2896
  | decide +kernel

theorem ok_root_2_5_11_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_2.l.v).add T4_5.r.v).add T5_11.l.v) T1_3.r T2_11.l T3_2.l T4_5.r T5_11.l suffix2896 = some suffix2896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_2.l.v).add T4_5.r.v).add T5_11.l.v) T1_3.r T2_11.l T3_2.l T4_5.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2896
  | decide +kernel

theorem ok_root_2_5_11_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_2.l.v).add T4_5.r.v).add T5_11.r.v) T1_3.r T2_11.l T3_2.l T4_5.r T5_11.r suffix2896 = some suffix2896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_2.l.v).add T4_5.r.v).add T5_11.r.v) T1_3.r T2_11.l T3_2.l T4_5.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2896
  | decide +kernel

theorem ok_root_2_5_11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_2.r.v).add T4_5.l.v).add T5_11.l.v) T1_3.r T2_11.l T3_2.r T4_5.l T5_11.l suffix2896 = some suffix2896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_2.r.v).add T4_5.l.v).add T5_11.l.v) T1_3.r T2_11.l T3_2.r T4_5.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2896
  | decide +kernel

theorem ok_root_2_5_11_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_2.r.v).add T4_5.l.v).add T5_11.r.v) T1_3.r T2_11.l T3_2.r T4_5.l T5_11.r suffix2896 = some suffix2897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_2.r.v).add T4_5.l.v).add T5_11.r.v) T1_3.r T2_11.l T3_2.r T4_5.l T5_11.r ([3434762521596370950] ++ tail) = some tail from by
      intro tail
      rfl) suffix2897
  | decide +kernel

theorem ok_root_2_5_11_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_2.r.v).add T4_5.r.v).add T5_11.l.v) T1_3.r T2_11.l T3_2.r T4_5.r T5_11.l suffix2897 = some suffix2897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_2.r.v).add T4_5.r.v).add T5_11.l.v) T1_3.r T2_11.l T3_2.r T4_5.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2897
  | decide +kernel

theorem ok_root_2_5_11_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_2.r.v).add T4_5.r.v).add T5_11.r.v) T1_3.r T2_11.l T3_2.r T4_5.r T5_11.r suffix2897 = some suffix2897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_2.r.v).add T4_5.r.v).add T5_11.r.v) T1_3.r T2_11.l T3_2.r T4_5.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2897
  | decide +kernel

theorem ok_root_2_5_11_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.l.v).add T4_5.l.v).add T5_11.l.v) T1_3.r T2_11.r T3_2.l T4_5.l T5_11.l suffix2897 = some suffix2897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.l.v).add T4_5.l.v).add T5_11.l.v) T1_3.r T2_11.r T3_2.l T4_5.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2897
  | decide +kernel

theorem ok_root_2_5_11_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.l.v).add T4_5.l.v).add T5_11.r.v) T1_3.r T2_11.r T3_2.l T4_5.l T5_11.r suffix2897 = some suffix2898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.l.v).add T4_5.l.v).add T5_11.r.v) T1_3.r T2_11.r T3_2.l T4_5.l T5_11.r ([3916902579375706950] ++ tail) = some tail from by
      intro tail
      rfl) suffix2898
  | decide +kernel

theorem ok_root_2_5_11_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.l.v).add T4_5.r.v).add T5_11.l.v) T1_3.r T2_11.r T3_2.l T4_5.r T5_11.l suffix2898 = some suffix2898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.l.v).add T4_5.r.v).add T5_11.l.v) T1_3.r T2_11.r T3_2.l T4_5.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2898
  | decide +kernel

theorem ok_root_2_5_11_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.l.v).add T4_5.r.v).add T5_11.r.v) T1_3.r T2_11.r T3_2.l T4_5.r T5_11.r suffix2898 = some suffix2898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.l.v).add T4_5.r.v).add T5_11.r.v) T1_3.r T2_11.r T3_2.l T4_5.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2898
  | decide +kernel

theorem ok_root_2_5_11_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.r.v).add T4_5.l.v).add T5_11.l.v) T1_3.r T2_11.r T3_2.r T4_5.l T5_11.l suffix2898 = some suffix2898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.r.v).add T4_5.l.v).add T5_11.l.v) T1_3.r T2_11.r T3_2.r T4_5.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2898
  | decide +kernel

theorem ok_root_2_5_11_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.r.v).add T4_5.l.v).add T5_11.r.v) T1_3.r T2_11.r T3_2.r T4_5.l T5_11.r suffix2898 = some suffix2899 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.r.v).add T4_5.l.v).add T5_11.r.v) T1_3.r T2_11.r T3_2.r T4_5.l T5_11.r ([4502097560676257798] ++ tail) = some tail from by
      intro tail
      rfl) suffix2899
  | decide +kernel

theorem ok_root_2_5_11_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.r.v).add T4_5.r.v).add T5_11.l.v) T1_3.r T2_11.r T3_2.r T4_5.r T5_11.l suffix2899 = some suffix2899 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.r.v).add T4_5.r.v).add T5_11.l.v) T1_3.r T2_11.r T3_2.r T4_5.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2899
  | decide +kernel

theorem ok_root_2_5_11_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.r.v).add T4_5.r.v).add T5_11.r.v) T1_3.r T2_11.r T3_2.r T4_5.r T5_11.r suffix2899 = some suffix2900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_2.r.v).add T4_5.r.v).add T5_11.r.v) T1_3.r T2_11.r T3_2.r T4_5.r T5_11.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2900
  | decide +kernel

theorem ok_root_2_5_11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_3.v).add T2_11.v).add T3_2.v).add T4_5.v).add T5_11.v) T1_3 T2_11 T3_2 T4_5 T5_11 suffix2598 = some suffix2900 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_3 T2_11 T3_2 T4_5 T5_11 suffix2599 = some suffix2900
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2896)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2639)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2603)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2603)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2600)
            · exact ok_root_2_5_11_b0
            · exact ok_root_2_5_11_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2603)
            · exact ok_root_2_5_11_b2
            · exact ok_root_2_5_11_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2639)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2605)
            · exact ok_root_2_5_11_b4
            · exact ok_root_2_5_11_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2639)
            · exact ok_root_2_5_11_b6
            · exact ok_root_2_5_11_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2653)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2653)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2642)
            · exact ok_root_2_5_11_b8
            · exact ok_root_2_5_11_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2653)
            · exact ok_root_2_5_11_b10
            · exact ok_root_2_5_11_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2895)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2659)
            · exact ok_root_2_5_11_b12
            · exact ok_root_2_5_11_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2895)
            · exact ok_root_2_5_11_b14
            · exact ok_root_2_5_11_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2897)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2896)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2896)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2896)
            · exact ok_root_2_5_11_b16
            · exact ok_root_2_5_11_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2896)
            · exact ok_root_2_5_11_b18
            · exact ok_root_2_5_11_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2897)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2896)
            · exact ok_root_2_5_11_b20
            · exact ok_root_2_5_11_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2897)
            · exact ok_root_2_5_11_b22
            · exact ok_root_2_5_11_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2898)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2898)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2897)
            · exact ok_root_2_5_11_b24
            · exact ok_root_2_5_11_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2898)
            · exact ok_root_2_5_11_b26
            · exact ok_root_2_5_11_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2899)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2898)
            · exact ok_root_2_5_11_b28
            · exact ok_root_2_5_11_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2899)
            · exact ok_root_2_5_11_b30
            · exact ok_root_2_5_11_b31

theorem ok_root_2_5 : run_root_2 T4_5 suffix2268 = some suffix2900 := by
  have h12 : allH [] run_root_2_5 suffix2900 = some suffix2900 := rfl
  have h11 := prepend (f := run_root_2_5) ok_root_2_5_11 h12
  have h10 := prepend (f := run_root_2_5) ok_root_2_5_10 h11
  have h9 := prepend (f := run_root_2_5) ok_root_2_5_9 h10
  have h8 := prepend (f := run_root_2_5) ok_root_2_5_8 h9
  have h7 := prepend (f := run_root_2_5) ok_root_2_5_7 h8
  have h6 := prepend (f := run_root_2_5) ok_root_2_5_6 h7
  have h5 := prepend (f := run_root_2_5) ok_root_2_5_5 h6
  have h4 := prepend (f := run_root_2_5) ok_root_2_5_4 h5
  have h3 := prepend (f := run_root_2_5) ok_root_2_5_3 h4
  have h2 := prepend (f := run_root_2_5) ok_root_2_5_2 h3
  have h1 := prepend (f := run_root_2_5) ok_root_2_5_1 h2
  have h0 := prepend (f := run_root_2_5) ok_root_2_5_0 h1
  exact h0

theorem ok_root_2_6 : run_root_2 T4_6 suffix2900 = some suffix2902 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([4610927188325696454, 3426163978725007366] ++ tail) = some tail from by
      intro tail
      rfl) suffix2902
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix2902 = some suffix2902 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2902
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix2902 = some suffix2902 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2902
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix2902 = some suffix2902 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2902
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix2902 = some suffix2902 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2902
  | decide +kernel

theorem ok_root_2_11 : run_root_2 T4_11 suffix2902 = some suffix2902 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2902
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix12 = some suffix2902 := by
  have h12 : allH [] run_root_2 suffix2902 = some suffix2902 := rfl
  have h11 := prepend (f := run_root_2) ok_root_2_11 h12
  have h10 := prepend (f := run_root_2) ok_root_2_10 h11
  have h9 := prepend (f := run_root_2) ok_root_2_9 h10
  have h8 := prepend (f := run_root_2) ok_root_2_8 h9
  have h7 := prepend (f := run_root_2) ok_root_2_7 h8
  have h6 := prepend (f := run_root_2) ok_root_2_6 h7
  have h5 := prepend (f := run_root_2) ok_root_2_5 h6
  have h4 := prepend (f := run_root_2) ok_root_2_4 h5
  have h3 := prepend (f := run_root_2) ok_root_2_3 h4
  have h2 := prepend (f := run_root_2) ok_root_2_2 h3
  have h1 := prepend (f := run_root_2) ok_root_2_1 h2
  have h0 := prepend (f := run_root_2) ok_root_2_0 h1
  exact h0

noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_3.v).add T2_11.v).add T3_3.v).add v.v) T1_3 T2_11 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix2902 = some suffix2902 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2902
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix2902 = some suffix2902 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2902
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix2902 = some suffix2902 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2902
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix2902 = some suffix2907 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([0, 17, 3670440355882248834, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2907
  | decide +kernel

noncomputable def run_root_3_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_3.v).add T2_11.v).add T3_3.v).add T4_4.v).add v.v) T1_3 T2_11 T3_3 T4_4 v

theorem ok_root_3_4_0_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_3.l.v).add T4_4.l.v).add T5_0.l.v) T1_3.l T2_11.l T3_3.l T4_4.l T5_0.l suffix2908 = some suffix2961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_3.l.v).add T4_4.l.v).add T5_0.l.v) T1_3.l T2_11.l T3_3.l T4_4.l T5_0.l ([0, 17, 17, 17, 0, 17, 17, 17, 3377707827153996482, 17, 17, 17, 17, 17, 17, 17, 2080671126719626854, 17, 17, 17, 17, 17, 17, 17, 3535624772912510930, 17, 17, 17, 17, 17, 17, 17, 2432532964073020010, 17, 17, 17, 17, 17, 17, 17, 17, 2657131273475394418, 17, 17, 17, 17, 3017419669018044186, 3499304974981969962, 17, 17, 2485995007993104434, 3089477546912569714, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2961
  | decide +kernel

theorem ok_root_3_4_0_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_3.l.v).add T4_4.l.v).add T5_0.r.v) T1_3.l T2_11.l T3_3.l T4_4.l T5_0.r suffix2961 = some suffix2979 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_3.l.v).add T4_4.l.v).add T5_0.r.v) T1_3.l T2_11.l T3_3.l T4_4.l T5_0.r ([0, 3377707483942026318, 3940657338168187842, 4464024597607488686, 17, 4300944638753619134, 3661433517404539426, 4607373924807556066, 3490297350339984894, 3386713837441305378, 4553145857335131678, 4112146419278682450, 17, 3886613988751018146, 4607603319530142106, 5, 3670441232809253258, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2979
  | decide +kernel

theorem ok_root_3_4_0_b2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_3.l.l T2_11.l.l T3_3.l.l T4_4.r.l T5_0.l.l suffix2980 = some suffix3013 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_3.l.l T2_11.l.l T3_3.l.l T4_4.r.l T5_0.l.l ([0, 17, 17, 17, 4327966244749608002, 17, 17, 17, 17, 17, 17, 3458771139498517938, 667, 17, 17, 17, 17, 17, 17, 4201865876853080446, 4607190190847738222, 17, 17, 17, 17, 17, 2972383436752070226, 3652426585252209486, 975, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3013
  | decide +kernel

theorem ok_root_3_4_0_b2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_3.l.l T2_11.l.l T3_3.l.l T4_4.r.l T5_0.l.r suffix3013 = some suffix3046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_3.l.l T2_11.l.l T3_3.l.l T4_4.r.l T5_0.l.r ([0, 3823563515980138274, 4607480615096830042, 4607655777105650954, 4608539852472862298, 17, 17, 17, 4607470784450545058, 667, 3616398452533828774, 667, 667, 17, 17, 17, 667, 4075765915912217746, 4562682981709862202, 4607832442514760374, 21, 17, 17, 17, 21, 3242599968272353018, 3526951790807357498, 667, 4608329911135368546, 17, 17, 3832570561421321418, 4418038890583737554] ++ tail) = some tail from by
      intro tail
      rfl) suffix3046
  | decide +kernel

theorem ok_root_3_4_0_b2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_3.l.l T2_11.l.l T3_3.l.l T4_4.r.r T5_0.l.l suffix3046 = some suffix3073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_3.l.l T2_11.l.l T3_3.l.l T4_4.r.r T5_0.l.l ([0, 4607549692085277182, 4607963219648021270, 21, 17, 21, 4526123967298499294, 4607619906034205694, 4608164971769180734, 21, 17, 17, 4607373203708826166, 21, 4580810145124810758, 21, 21, 1, 21, 4607427045745156126, 4607840633428926838, 4608372315928584206, 21, 17, 4345980592482665030, 1, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3073
  | decide +kernel

theorem ok_root_3_4_0_b2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_3.l.l T2_11.l.l T3_3.l.l T4_4.r.r T5_0.l.r suffix3073 = some suffix3104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_3.l.l T2_11.l.l T3_3.l.l T4_4.r.r T5_0.l.r ([0, 21, 21, 21, 21, 21, 21, 21, 4608297316228064594, 4609084660358653610, 21, 21, 4607250341454501066, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 4608408135493542614, 21, 21, 21, 4607391852430566038, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3104
  | decide +kernel

theorem ok_root_3_4_0_b2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_3.l.l T2_11.l.l T3_3.l.r T4_4.r.l T5_0.l.l suffix3104 = some suffix3105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_3.l.l T2_11.l.l T3_3.l.r T4_4.r.l T5_0.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3105
  | decide +kernel

theorem ok_root_3_4_0_b2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_3.l.l T2_11.l.l T3_3.l.r T4_4.r.l T5_0.l.r suffix3105 = some suffix3138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_3.l.l T2_11.l.l T3_3.l.r T4_4.r.l T5_0.l.r ([0, 17, 17, 17, 21, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 21, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3138
  | decide +kernel

theorem ok_root_3_4_0_b2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_3.l.l T2_11.l.l T3_3.l.r T4_4.r.r T5_0.l.l suffix3138 = some suffix3139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_3.l.l T2_11.l.l T3_3.l.r T4_4.r.r T5_0.l.l ([3787534161219724754] ++ tail) = some tail from by
      intro tail
      rfl) suffix3139
  | decide +kernel

theorem ok_root_3_4_0_b2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_3.l.l T2_11.l.l T3_3.l.r T4_4.r.r T5_0.l.r suffix3139 = some suffix3140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_3.l.l T2_11.l.l T3_3.l.r T4_4.r.r T5_0.l.r ([4075764511257503466] ++ tail) = some tail from by
      intro tail
      rfl) suffix3140
  | decide +kernel

theorem ok_root_3_4_0_b2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_3.l.l T2_11.l.r T3_3.l.l T4_4.r.l T5_0.l.l suffix3140 = some suffix3172 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_3.l.l T2_11.l.r T3_3.l.l T4_4.r.l T5_0.l.l ([0, 17, 17, 2882310207183816570, 667, 17, 17, 17, 17, 17, 17, 2224784481614178674, 675, 17, 17, 17, 17, 17, 2161735478575368314, 675, 675, 17, 17, 17, 17, 17, 1207104265094646482, 2233792480210282346, 675, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3172
  | decide +kernel

theorem ok_root_3_4_0_b2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_3.l.l T2_11.l.r T3_3.l.l T4_4.r.l T5_0.l.r suffix3172 = some suffix3205 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_3.l.l T2_11.l.r T3_3.l.l T4_4.r.l T5_0.l.r ([0, 667, 1901019211657306110, 667, 667, 17, 17, 17, 667, 653029045345415126, 888460949592825854, 667, 667, 17, 17, 17, 1003, 2143721694278785506, 2234919560195087050, 667, 667, 17, 17, 1003, 1003, 995717008555572358, 1298526779186617470, 675, 979, 17, 17, 675, 3004149522088599206] ++ tail) = some tail from by
      intro tail
      rfl) suffix3205
  | decide +kernel

theorem ok_root_3_4_0_b2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_3.l.l T2_11.l.r T3_3.l.l T4_4.r.r T5_0.l.l suffix3205 = some suffix3238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_3.l.l T2_11.l.r T3_3.l.l T4_4.r.r T5_0.l.l ([0, 675, 667, 4607900676980527894, 4608472817102656538, 17, 3751504599856502290, 4445058564472984406, 4607364098310935558, 675, 675, 679, 679, 17, 3287633615234475954, 4039734327720203522, 4318957418440938914, 975, 975, 4608147809767137390, 4608728789166682370, 3715476327313998734, 3886613259019166694, 4607259198725632166, 4607532014678876598, 975, 675, 679, 679, 3278627009133700378, 3377706338273871266, 4219879013267497550, 4481087903114175166] ++ tail) = some tail from by
      intro tail
      rfl) suffix3238
  | decide +kernel

theorem ok_root_3_4_0_b2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_3.l.l T2_11.l.r T3_3.l.l T4_4.r.r T5_0.l.r suffix3238 = some suffix3271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_3.l.l T2_11.l.r T3_3.l.l T4_4.r.r T5_0.l.r ([0, 667, 667, 4608890476855641506, 21, 667, 667, 4607865543820645658, 21, 667, 667, 679, 667, 675, 667, 1007, 667, 667, 667, 4608970561318380326, 21, 1007, 667, 4607954346966450894, 21, 675, 667, 979, 667, 675, 667, 1007, 667] ++ tail) = some tail from by
      intro tail
      rfl) suffix3271
  | decide +kernel

theorem ok_root_3_4_0_b2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_3.l.l T2_11.l.r T3_3.l.r T4_4.r.l T5_0.l.l suffix3271 = some suffix3272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_3.l.l T2_11.l.r T3_3.l.r T4_4.r.l T5_0.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3272
  | decide +kernel

theorem ok_root_3_4_0_b2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_3.l.l T2_11.l.r T3_3.l.r T4_4.r.l T5_0.l.r suffix3272 = some suffix3303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_0.l.r.v) T1_3.l.l T2_11.l.r T3_3.l.r T4_4.r.l T5_0.l.r ([0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3303
  | decide +kernel

theorem ok_root_3_4_0_b2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_3.l.l T2_11.l.r T3_3.l.r T4_4.r.r T5_0.l.l suffix3303 = some suffix3304 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_0.l.l.v) T1_3.l.l T2_11.l.r T3_3.l.r T4_4.r.r T5_0.l.l ([3850584152577836658] ++ tail) = some tail from by
      intro tail
      rfl) suffix3304
  | decide +kernel

theorem ok_root_3_4_0_b2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_3.l.l T2_11.l.r T3_3.l.r T4_4.r.r T5_0.l.r suffix3304 = some suffix3337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_0.l.r.v) T1_3.l.l T2_11.l.r T3_3.l.r T4_4.r.r T5_0.l.r ([0, 17, 4030727673346991906, 17, 21, 17, 17, 17, 17, 17, 17, 4048741634046924410, 4580166076166559538, 17, 17, 17, 17, 17, 4084771668082672914, 4508109740947923686, 21, 17, 17, 17, 21, 17, 3580368355575637698, 4111792776464270442, 4589174353910277266, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3337
  | decide +kernel

theorem ok_root_3_4_0_b2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.l.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_3.l.r T2_11.l.l T3_3.l.l T4_4.r.l T5_0.l.l suffix3337 = some suffix3338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.l.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_0.l.l.v) T1_3.l.r T2_11.l.l T3_3.l.l T4_4.r.l T5_0.l.l ([3733492078539736138] ++ tail) = some tail from by
      intro tail
      rfl) suffix3338
  | decide +kernel


end MUB6Joint.Seed0Native.Slab03_11
