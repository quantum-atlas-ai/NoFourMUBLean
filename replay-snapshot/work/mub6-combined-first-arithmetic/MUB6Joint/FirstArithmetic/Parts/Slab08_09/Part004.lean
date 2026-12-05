import MUB6Joint.FirstArithmetic.Parts.Slab08_09.Part003

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab08_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_8_7_5_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_8.l.v).add T4_7.l.v).add T5_5.r.v) T1_8.r T2_9.r T3_8.l T4_7.l T5_5.r suffix3778 = some suffix4081 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_8.r T2_9.r T3_8.l T4_7.l T5_5.r suffix3779 = some suffix4081
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix3909)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3847)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3843)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3813)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3812)
            · exact ok_root_8_7_5_b25_b0
            · exact ok_root_8_7_5_b25_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3842)
            · exact ok_root_8_7_5_b25_b2
            · exact ok_root_8_7_5_b25_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3845)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3844)
            · exact ok_root_8_7_5_b25_b4
            · exact ok_root_8_7_5_b25_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3846)
            · exact ok_root_8_7_5_b25_b6
            · exact ok_root_8_7_5_b25_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3905)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3881)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3880)
            · exact ok_root_8_7_5_b25_b8
            · exact ok_root_8_7_5_b25_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3904)
            · exact ok_root_8_7_5_b25_b10
            · exact ok_root_8_7_5_b25_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3907)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3906)
            · exact ok_root_8_7_5_b25_b12
            · exact ok_root_8_7_5_b25_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3908)
            · exact ok_root_8_7_5_b25_b14
            · exact ok_root_8_7_5_b25_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4009)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3977)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3943)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3942)
            · exact ok_root_8_7_5_b25_b16
            · exact ok_root_8_7_5_b25_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3976)
            · exact ok_root_8_7_5_b25_b18
            · exact ok_root_8_7_5_b25_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4007)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4006)
            · exact ok_root_8_7_5_b25_b20
            · exact ok_root_8_7_5_b25_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4008)
            · exact ok_root_8_7_5_b25_b22
            · exact ok_root_8_7_5_b25_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4077)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4043)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4042)
            · exact ok_root_8_7_5_b25_b24
            · exact ok_root_8_7_5_b25_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4076)
            · exact ok_root_8_7_5_b25_b26
            · exact ok_root_8_7_5_b25_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4079)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4078)
            · exact ok_root_8_7_5_b25_b28
            · exact ok_root_8_7_5_b25_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4080)
            · exact ok_root_8_7_5_b25_b30
            · exact ok_root_8_7_5_b25_b31

theorem ok_root_8_7_5_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_8.r T2_9.r T3_8.l T4_7.r T5_5.l suffix4081 = some suffix4087 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_8.r T2_9.r T3_8.l T4_7.r T5_5.l ([0, 5, 5, 1150489382889774066, 5, 1200556743994678106] ++ tail) = some tail from by
      intro tail
      rfl) suffix4087
  | decide +kernel

theorem ok_root_8_7_5_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_8.r T2_9.r T3_8.l T4_7.r T5_5.r suffix4087 = some suffix4102 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_8.r T2_9.r T3_8.l T4_7.r T5_5.r ([0, 1164193042027347966, 1, 5, 998149631567298558, 790974814118547454, 285859826255994694, 51821843691466750, 942963159495851750, 7445417780731670, 1, 403489977851887222, 7278617135689694, 7806246229180094, 7673935140318886] ++ tail) = some tail from by
      intro tail
      rfl) suffix4102
  | decide +kernel

theorem ok_root_8_7_5_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_8.r T2_9.r T3_8.r T4_7.l T5_5.l suffix4102 = some suffix4103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_8.r T2_9.r T3_8.r T4_7.l T5_5.l ([710951780212546234] ++ tail) = some tail from by
      intro tail
      rfl) suffix4103
  | decide +kernel

theorem ok_root_8_7_5_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_8.r T2_9.r T3_8.r T4_7.l T5_5.r suffix4103 = some suffix4104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_8.r T2_9.r T3_8.r T4_7.l T5_5.r ([932241432021220878] ++ tail) = some tail from by
      intro tail
      rfl) suffix4104
  | decide +kernel

theorem ok_root_8_7_5_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_8.r.v).add T4_7.r.v).add T5_5.l.v) T1_8.r T2_9.r T3_8.r T4_7.r T5_5.l suffix4104 = some suffix4104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_8.r.v).add T4_7.r.v).add T5_5.l.v) T1_8.r T2_9.r T3_8.r T4_7.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4104
  | decide +kernel

theorem ok_root_8_7_5_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_8.r T2_9.r T3_8.r T4_7.r T5_5.r suffix4104 = some suffix4105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_8.r T2_9.r T3_8.r T4_7.r T5_5.r ([7788457027985054] ++ tail) = some tail from by
      intro tail
      rfl) suffix4105
  | decide +kernel

theorem ok_root_8_7_5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_8.v).add T2_9.v).add T3_8.v).add T4_7.v).add T5_5.v) T1_8 T2_9 T3_8 T4_7 T5_5 suffix3237 = some suffix4105 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_8 T2_9 T3_8 T4_7 T5_5 suffix3238 = some suffix4105
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix3268)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3252)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3252)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3250)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3244)
            · exact ok_root_8_7_5_b0
            · exact ok_root_8_7_5_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3251)
            · exact ok_root_8_7_5_b2
            · exact ok_root_8_7_5_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3252)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3252)
            · exact ok_root_8_7_5_b4
            · exact ok_root_8_7_5_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3252)
            · exact ok_root_8_7_5_b6
            · exact ok_root_8_7_5_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3268)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3267)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3257)
            · exact ok_root_8_7_5_b8
            · exact ok_root_8_7_5_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3267)
            · exact ok_root_8_7_5_b10
            · exact ok_root_8_7_5_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3268)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3268)
            · exact ok_root_8_7_5_b12
            · exact ok_root_8_7_5_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3268)
            · exact ok_root_8_7_5_b14
            · exact ok_root_8_7_5_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3564)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3562)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3548)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3405)
            · exact ok_root_8_7_5_b16
            · exact ok_root_8_7_5_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3554)
            · exact ok_root_8_7_5_b18
            · exact ok_root_8_7_5_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3563)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3562)
            · exact ok_root_8_7_5_b20
            · exact ok_root_8_7_5_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3563)
            · exact ok_root_8_7_5_b22
            · exact ok_root_8_7_5_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4102)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4081)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3778)
            · exact ok_root_8_7_5_b24
            · exact ok_root_8_7_5_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4087)
            · exact ok_root_8_7_5_b26
            · exact ok_root_8_7_5_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4104)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4103)
            · exact ok_root_8_7_5_b28
            · exact ok_root_8_7_5_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4104)
            · exact ok_root_8_7_5_b30
            · exact ok_root_8_7_5_b31

theorem ok_root_8_7_6 : run_root_8_7 T5_6 suffix4105 = some suffix4124 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_6 ([0, 1, 2129144086112874214, 7347050029313558, 1, 0, 422359636556419070, 9, 7804841034755582, 7365577582735038, 7984955307298078, 1, 9, 9, 8249086799129886, 7906451580104102, 7445571238596502, 8152347622394850, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4124
  | decide +kernel

theorem ok_root_8_7_7 : run_root_8_7 T5_7 suffix4124 = some suffix4124 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4124
  | decide +kernel

theorem ok_root_8_7_8 : run_root_8_7 T5_8 suffix4124 = some suffix4124 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4124
  | decide +kernel

theorem ok_root_8_7_9 : run_root_8_7 T5_9 suffix4124 = some suffix4124 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4124
  | decide +kernel

theorem ok_root_8_7_10 : run_root_8_7 T5_10 suffix4124 = some suffix4124 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4124
  | decide +kernel

theorem ok_root_8_7_11 : run_root_8_7 T5_11 suffix4124 = some suffix4124 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4124
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix3233 = some suffix4124 := by
  have h12 : allH [] run_root_8_7 suffix4124 = some suffix4124 := rfl
  have h11 := prepend (f := run_root_8_7) ok_root_8_7_11 h12
  have h10 := prepend (f := run_root_8_7) ok_root_8_7_10 h11
  have h9 := prepend (f := run_root_8_7) ok_root_8_7_9 h10
  have h8 := prepend (f := run_root_8_7) ok_root_8_7_8 h9
  have h7 := prepend (f := run_root_8_7) ok_root_8_7_7 h8
  have h6 := prepend (f := run_root_8_7) ok_root_8_7_6 h7
  have h5 := prepend (f := run_root_8_7) ok_root_8_7_5 h6
  have h4 := prepend (f := run_root_8_7) ok_root_8_7_4 h5
  have h3 := prepend (f := run_root_8_7) ok_root_8_7_3 h4
  have h2 := prepend (f := run_root_8_7) ok_root_8_7_2 h3
  have h1 := prepend (f := run_root_8_7) ok_root_8_7_1 h2
  have h0 := prepend (f := run_root_8_7) ok_root_8_7_0 h1
  exact h0

theorem ok_root_8_8 : run_root_8 T4_8 suffix4124 = some suffix4126 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4126
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix4126 = some suffix4126 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4126
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix4126 = some suffix4126 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4126
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix4126 = some suffix4126 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4126
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix2752 = some suffix4126 := by
  have h12 : allH [] run_root_8 suffix4126 = some suffix4126 := rfl
  have h11 := prepend (f := run_root_8) ok_root_8_11 h12
  have h10 := prepend (f := run_root_8) ok_root_8_10 h11
  have h9 := prepend (f := run_root_8) ok_root_8_9 h10
  have h8 := prepend (f := run_root_8) ok_root_8_8 h9
  have h7 := prepend (f := run_root_8) ok_root_8_7 h8
  have h6 := prepend (f := run_root_8) ok_root_8_6 h7
  have h5 := prepend (f := run_root_8) ok_root_8_5 h6
  have h4 := prepend (f := run_root_8) ok_root_8_4 h5
  have h3 := prepend (f := run_root_8) ok_root_8_3 h4
  have h2 := prepend (f := run_root_8) ok_root_8_2 h3
  have h1 := prepend (f := run_root_8) ok_root_8_1 h2
  have h0 := prepend (f := run_root_8) ok_root_8_0 h1
  exact h0

theorem ok_root_9 : run_root T3_9 suffix4126 = some suffix4132 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([2505479322332291070, 2485993001041448198, 1324054290994980742, 850987051678440750, 0, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4132
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix4132 = some suffix4137 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([0, 909432463561448918, 1913154637182143130, 610318642058129406, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4137
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix4137 = some suffix4145 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([0, 179611827988016430, 0, 0, 0, 639507734083267386, 8986799261821802, 8327642980157826] ++ tail) = some tail from by
      intro tail
      rfl) suffix4145
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_8.v).add T2_9.v) T1_8 T2_9 L3 L4 L5 suffix0 = some suffix4145 := by
  have h12 : allH [] run_root suffix4145 = some suffix4145 := rfl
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


end MUB6Joint.Seed0Native.Slab08_09
