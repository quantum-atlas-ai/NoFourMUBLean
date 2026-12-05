import MUB6Joint.FirstArithmetic.Parts.Slab01_02.Part004

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab01_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_11_8_2_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.r.v).add T3_11.l.v).add T4_8.r.v).add T5_2.r.v) T1_1.r T2_2.r T3_11.l T4_8.r T5_2.r suffix3895 = some suffix3896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.r.v).add T3_11.l.v).add T4_8.r.v).add T5_2.r.v) T1_1.r T2_2.r T3_11.l T4_8.r T5_2.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3896
  | decide +kernel

theorem ok_root_11_8_2_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.r.v).add T3_11.r.v).add T4_8.l.v).add T5_2.l.v) T1_1.r T2_2.r T3_11.r T4_8.l T5_2.l suffix3896 = some suffix3896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.r.v).add T3_11.r.v).add T4_8.l.v).add T5_2.l.v) T1_1.r T2_2.r T3_11.r T4_8.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3896
  | decide +kernel

theorem ok_root_11_8_2_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.r.v).add T3_11.r.v).add T4_8.l.v).add T5_2.r.v) T1_1.r T2_2.r T3_11.r T4_8.l T5_2.r suffix3896 = some suffix3897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.r.v).add T3_11.r.v).add T4_8.l.v).add T5_2.r.v) T1_1.r T2_2.r T3_11.r T4_8.l T5_2.r ([3362634547217729802] ++ tail) = some tail from by
      intro tail
      rfl) suffix3897
  | decide +kernel

theorem ok_root_11_8_2_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.r.v).add T3_11.r.v).add T4_8.r.v).add T5_2.l.v) T1_1.r T2_2.r T3_11.r T4_8.r T5_2.l suffix3897 = some suffix3897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.r.v).add T3_11.r.v).add T4_8.r.v).add T5_2.l.v) T1_1.r T2_2.r T3_11.r T4_8.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3897
  | decide +kernel

theorem ok_root_11_8_2_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.r.v).add T3_11.r.v).add T4_8.r.v).add T5_2.r.v) T1_1.r T2_2.r T3_11.r T4_8.r T5_2.r suffix3897 = some suffix3898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.r.v).add T3_11.r.v).add T4_8.r.v).add T5_2.r.v) T1_1.r T2_2.r T3_11.r T4_8.r T5_2.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3898
  | decide +kernel

theorem ok_root_11_8_2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_1.v).add T2_2.v).add T3_11.v).add T4_8.v).add T5_2.v) T1_1 T2_2 T3_11 T4_8 T5_2 suffix3317 = some suffix3898 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_1 T2_2 T3_11 T4_8 T5_2 suffix3318 = some suffix3898
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix3851)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3325)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3324)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3323)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3322)
            · exact ok_root_11_8_2_b0
            · exact ok_root_11_8_2_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3323)
            · exact ok_root_11_8_2_b2
            · exact ok_root_11_8_2_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3325)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3324)
            · exact ok_root_11_8_2_b4
            · exact ok_root_11_8_2_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3325)
            · exact ok_root_11_8_2_b6
            · exact ok_root_11_8_2_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3848)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3838)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3448)
            · exact ok_root_11_8_2_b8
            · exact ok_root_11_8_2_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3839)
            · exact ok_root_11_8_2_b10
            · exact ok_root_11_8_2_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3850)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3849)
            · exact ok_root_11_8_2_b12
            · exact ok_root_11_8_2_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3850)
            · exact ok_root_11_8_2_b14
            · exact ok_root_11_8_2_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3851)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3851)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3851)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3851)
            · exact ok_root_11_8_2_b16
            · exact ok_root_11_8_2_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3851)
            · exact ok_root_11_8_2_b18
            · exact ok_root_11_8_2_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3851)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3851)
            · exact ok_root_11_8_2_b20
            · exact ok_root_11_8_2_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3851)
            · exact ok_root_11_8_2_b22
            · exact ok_root_11_8_2_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3896)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3894)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3855)
            · exact ok_root_11_8_2_b24
            · exact ok_root_11_8_2_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3895)
            · exact ok_root_11_8_2_b26
            · exact ok_root_11_8_2_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3897)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3896)
            · exact ok_root_11_8_2_b28
            · exact ok_root_11_8_2_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3897)
            · exact ok_root_11_8_2_b30
            · exact ok_root_11_8_2_b31

theorem ok_root_11_8_3 : run_root_11_8 T5_3 suffix3898 = some suffix3921 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_8 T5_3 ([0, 0, 1453479052747741946, 1106526508710910990, 2020712162187549742, 1795471148700409238, 1652741894461306850, 1579892531449374914, 2309826845064829866, 2174147170050915194, 0, 1543059012344626942, 9, 3083482885819652994, 2884910999944833706, 0, 2427157800764253226, 9, 2742031022988675146, 9, 9, 3236543086320044178, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3921
  | decide +kernel

theorem ok_root_11_8_4 : run_root_11_8 T5_4 suffix3921 = some suffix3921 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_8 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3921
  | decide +kernel

theorem ok_root_11_8_5 : run_root_11_8 T5_5 suffix3921 = some suffix3921 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_8 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3921
  | decide +kernel

theorem ok_root_11_8_6 : run_root_11_8 T5_6 suffix3921 = some suffix3921 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_8 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3921
  | decide +kernel

theorem ok_root_11_8_7 : run_root_11_8 T5_7 suffix3921 = some suffix3921 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_8 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3921
  | decide +kernel

theorem ok_root_11_8_8 : run_root_11_8 T5_8 suffix3921 = some suffix3921 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_8 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3921
  | decide +kernel

theorem ok_root_11_8_9 : run_root_11_8 T5_9 suffix3921 = some suffix3921 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_8 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3921
  | decide +kernel

theorem ok_root_11_8_10 : run_root_11_8 T5_10 suffix3921 = some suffix3921 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_8 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3921
  | decide +kernel

theorem ok_root_11_8_11 : run_root_11_8 T5_11 suffix3921 = some suffix3921 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_8 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3921
  | decide +kernel

theorem ok_root_11_8 : run_root_11 T4_8 suffix3315 = some suffix3921 := by
  have h12 : allH [] run_root_11_8 suffix3921 = some suffix3921 := rfl
  have h11 := prepend (f := run_root_11_8) ok_root_11_8_11 h12
  have h10 := prepend (f := run_root_11_8) ok_root_11_8_10 h11
  have h9 := prepend (f := run_root_11_8) ok_root_11_8_9 h10
  have h8 := prepend (f := run_root_11_8) ok_root_11_8_8 h9
  have h7 := prepend (f := run_root_11_8) ok_root_11_8_7 h8
  have h6 := prepend (f := run_root_11_8) ok_root_11_8_6 h7
  have h5 := prepend (f := run_root_11_8) ok_root_11_8_5 h6
  have h4 := prepend (f := run_root_11_8) ok_root_11_8_4 h5
  have h3 := prepend (f := run_root_11_8) ok_root_11_8_3 h4
  have h2 := prepend (f := run_root_11_8) ok_root_11_8_2 h3
  have h1 := prepend (f := run_root_11_8) ok_root_11_8_1 h2
  have h0 := prepend (f := run_root_11_8) ok_root_11_8_0 h1
  exact h0

theorem ok_root_11_9 : run_root_11 T4_9 suffix3921 = some suffix3923 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_9 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3923
  | decide +kernel

theorem ok_root_11_10 : run_root_11 T4_10 suffix3923 = some suffix3923 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3923
  | decide +kernel

theorem ok_root_11_11 : run_root_11 T4_11 suffix3923 = some suffix3923 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3923
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix3002 = some suffix3923 := by
  have h12 : allH [] run_root_11 suffix3923 = some suffix3923 := rfl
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

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_1.v).add T2_2.v) T1_1 T2_2 L3 L4 L5 suffix0 = some suffix3923 := by
  have h12 : allH [] run_root suffix3923 = some suffix3923 := rfl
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


end MUB6Joint.Seed0Native.Slab01_02
