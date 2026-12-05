import MUB6Joint.FirstArithmetic.Parts.Slab06_04.Part004

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab06_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_4_6_4_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_4.r.v).add T4_6.l.v).add T5_4.l.v) T1_6.r T2_4.r T3_4.r T4_6.l T5_4.l suffix4884 = some suffix4884 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_4.r.v).add T4_6.l.v).add T5_4.l.v) T1_6.r T2_4.r T3_4.r T4_6.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4884
  | decide +kernel

theorem ok_root_4_6_4_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_4.r.v).add T4_6.l.v).add T5_4.r.v) T1_6.r T2_4.r T3_4.r T4_6.l T5_4.r suffix4884 = some suffix4884 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_4.r.v).add T4_6.l.v).add T5_4.r.v) T1_6.r T2_4.r T3_4.r T4_6.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4884
  | decide +kernel

theorem ok_root_4_6_4_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_4.r.v).add T4_6.r.v).add T5_4.l.v) T1_6.r T2_4.r T3_4.r T4_6.r T5_4.l suffix4884 = some suffix4884 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_4.r.v).add T4_6.r.v).add T5_4.l.v) T1_6.r T2_4.r T3_4.r T4_6.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4884
  | decide +kernel

theorem ok_root_4_6_4_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_4.r.v).add T4_6.r.v).add T5_4.r.v) T1_6.r T2_4.r T3_4.r T4_6.r T5_4.r suffix4884 = some suffix4885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_4.r.v).add T4_6.r.v).add T5_4.r.v) T1_6.r T2_4.r T3_4.r T4_6.r T5_4.r ([1864498377767464438] ++ tail) = some tail from by
      intro tail
      rfl) suffix4885
  | decide +kernel

theorem ok_root_4_6_4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_4.v).add T3_4.v).add T4_6.v).add T5_4.v) T1_6 T2_4 T3_4 T4_6 T5_4 suffix4195 = some suffix4885 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_6 T2_4 T3_4 T4_6 T5_4 suffix4196 = some suffix4885
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix4578)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4279)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4277)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4207)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4201)
            · exact ok_root_4_6_4_b0
            · exact ok_root_4_6_4_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4214)
            · exact ok_root_4_6_4_b2
            · exact ok_root_4_6_4_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4278)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4277)
            · exact ok_root_4_6_4_b4
            · exact ok_root_4_6_4_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4278)
            · exact ok_root_4_6_4_b6
            · exact ok_root_4_6_4_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4576)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4287)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4282)
            · exact ok_root_4_6_4_b8
            · exact ok_root_4_6_4_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4324)
            · exact ok_root_4_6_4_b10
            · exact ok_root_4_6_4_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4577)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4576)
            · exact ok_root_4_6_4_b12
            · exact ok_root_4_6_4_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4577)
            · exact ok_root_4_6_4_b14
            · exact ok_root_4_6_4_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4601)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4600)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4580)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4579)
            · exact ok_root_4_6_4_b16
            · exact ok_root_4_6_4_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4583)
            · exact ok_root_4_6_4_b18
            · exact ok_root_4_6_4_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4600)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4600)
            · exact ok_root_4_6_4_b20
            · exact ok_root_4_6_4_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4600)
            · exact ok_root_4_6_4_b22
            · exact ok_root_4_6_4_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4884)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4604)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4602)
            · exact ok_root_4_6_4_b24
            · exact ok_root_4_6_4_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4633)
            · exact ok_root_4_6_4_b26
            · exact ok_root_4_6_4_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4884)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4884)
            · exact ok_root_4_6_4_b28
            · exact ok_root_4_6_4_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4884)
            · exact ok_root_4_6_4_b30
            · exact ok_root_4_6_4_b31

theorem ok_root_4_6_5 : run_root_4_6 T5_5 suffix4885 = some suffix4928 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_5 ([0, 21, 610584263365865470, 556189250896515070, 727026011566723070, 0, 1, 1, 1, 637921433869627390, 1480121244323171750, 1, 1142237103910285310, 1, 1, 2110079430661213454, 1, 1, 1, 1353484322579483966, 1, 0, 1, 1, 628167644618772478, 6978845985181246, 21, 0, 21, 853936762281421786, 21, 7067012511813430, 807994064052739622, 1731487314878962490, 537153710664679422, 1235484811996487326, 1114758168978582886, 21, 21, 1190765728559528098, 464855550694259490, 744069725841281022, 204679875131863038] ++ tail) = some tail from by
      intro tail
      rfl) suffix4928
  | decide +kernel

theorem ok_root_4_6_6 : run_root_4_6 T5_6 suffix4928 = some suffix4929 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_6 ([7242329033805502] ++ tail) = some tail from by
      intro tail
      rfl) suffix4929
  | decide +kernel

theorem ok_root_4_6_7 : run_root_4_6 T5_7 suffix4929 = some suffix4929 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4929
  | decide +kernel

theorem ok_root_4_6_8 : run_root_4_6 T5_8 suffix4929 = some suffix4929 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4929
  | decide +kernel

theorem ok_root_4_6_9 : run_root_4_6 T5_9 suffix4929 = some suffix4929 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4929
  | decide +kernel

theorem ok_root_4_6_10 : run_root_4_6 T5_10 suffix4929 = some suffix4929 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4929
  | decide +kernel

theorem ok_root_4_6_11 : run_root_4_6 T5_11 suffix4929 = some suffix4929 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4929
  | decide +kernel

theorem ok_root_4_6 : run_root_4 T4_6 suffix4194 = some suffix4929 := by
  have h12 : allH [] run_root_4_6 suffix4929 = some suffix4929 := rfl
  have h11 := prepend (f := run_root_4_6) ok_root_4_6_11 h12
  have h10 := prepend (f := run_root_4_6) ok_root_4_6_10 h11
  have h9 := prepend (f := run_root_4_6) ok_root_4_6_9 h10
  have h8 := prepend (f := run_root_4_6) ok_root_4_6_8 h9
  have h7 := prepend (f := run_root_4_6) ok_root_4_6_7 h8
  have h6 := prepend (f := run_root_4_6) ok_root_4_6_6 h7
  have h5 := prepend (f := run_root_4_6) ok_root_4_6_5 h6
  have h4 := prepend (f := run_root_4_6) ok_root_4_6_4 h5
  have h3 := prepend (f := run_root_4_6) ok_root_4_6_3 h4
  have h2 := prepend (f := run_root_4_6) ok_root_4_6_2 h3
  have h1 := prepend (f := run_root_4_6) ok_root_4_6_1 h2
  have h0 := prepend (f := run_root_4_6) ok_root_4_6_0 h1
  exact h0

noncomputable def run_root_4_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_4.v).add T3_4.v).add T4_7.v).add v.v) T1_6 T2_4 T3_4 T4_7 v

theorem ok_root_4_7_0 : run_root_4_7 T5_0 suffix4929 = some suffix4929 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_7 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4929
  | decide +kernel

theorem ok_root_4_7_1 : run_root_4_7 T5_1 suffix4929 = some suffix4929 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_7 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4929
  | decide +kernel

theorem ok_root_4_7_2 : run_root_4_7 T5_2 suffix4929 = some suffix4929 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_7 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4929
  | decide +kernel

theorem ok_root_4_7_3 : run_root_4_7 T5_3 suffix4929 = some suffix4930 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_7 T5_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4930
  | decide +kernel

theorem ok_root_4_7_4_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_4.l.v).add T4_7.l.v).add T5_4.l.v) T1_6.l T2_4.l T3_4.l T4_7.l T5_4.l suffix4931 = some suffix4933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_4.l.v).add T4_7.l.v).add T5_4.l.v) T1_6.l T2_4.l T3_4.l T4_7.l T5_4.l ([0, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4933
  | decide +kernel

theorem ok_root_4_7_4_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_4.l.v).add T4_7.l.v).add T5_4.r.v) T1_6.l T2_4.l T3_4.l T4_7.l T5_4.r suffix4933 = some suffix4939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_4.l.v).add T4_7.l.v).add T5_4.r.v) T1_6.l T2_4.l T3_4.l T4_7.l T5_4.r ([0, 5, 2344997487741246106, 1715298994986425790, 5, 1885656816847690926] ++ tail) = some tail from by
      intro tail
      rfl) suffix4939
  | decide +kernel

theorem ok_root_4_7_4_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_4.l.v).add T4_7.r.v).add T5_4.l.v) T1_6.l T2_4.l T3_4.l T4_7.r T5_4.l suffix4939 = some suffix4939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_4.l.v).add T4_7.r.v).add T5_4.l.v) T1_6.l T2_4.l T3_4.l T4_7.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4939
  | decide +kernel

theorem ok_root_4_7_4_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_4.l.v).add T4_7.r.v).add T5_4.r.v) T1_6.l T2_4.l T3_4.l T4_7.r T5_4.r suffix4939 = some suffix4939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_4.l.v).add T4_7.r.v).add T5_4.r.v) T1_6.l T2_4.l T3_4.l T4_7.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4939
  | decide +kernel

theorem ok_root_4_7_4_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_4.r.v).add T4_7.l.v).add T5_4.l.v) T1_6.l T2_4.l T3_4.r T4_7.l T5_4.l suffix4939 = some suffix4939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_4.r.v).add T4_7.l.v).add T5_4.l.v) T1_6.l T2_4.l T3_4.r T4_7.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4939
  | decide +kernel

theorem ok_root_4_7_4_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_4.r.v).add T4_7.l.v).add T5_4.r.v) T1_6.l T2_4.l T3_4.r T4_7.l T5_4.r suffix4939 = some suffix4940 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_4.r.v).add T4_7.l.v).add T5_4.r.v) T1_6.l T2_4.l T3_4.r T4_7.l T5_4.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4940
  | decide +kernel

theorem ok_root_4_7_4_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_4.r.v).add T4_7.r.v).add T5_4.l.v) T1_6.l T2_4.l T3_4.r T4_7.r T5_4.l suffix4940 = some suffix4940 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_4.r.v).add T4_7.r.v).add T5_4.l.v) T1_6.l T2_4.l T3_4.r T4_7.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4940
  | decide +kernel

theorem ok_root_4_7_4_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_4.r.v).add T4_7.r.v).add T5_4.r.v) T1_6.l T2_4.l T3_4.r T4_7.r T5_4.r suffix4940 = some suffix4940 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_4.r.v).add T4_7.r.v).add T5_4.r.v) T1_6.l T2_4.l T3_4.r T4_7.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4940
  | decide +kernel

theorem ok_root_4_7_4_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_4.l.v).add T4_7.l.v).add T5_4.l.v) T1_6.l T2_4.r T3_4.l T4_7.l T5_4.l suffix4940 = some suffix4943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_4.l.v).add T4_7.l.v).add T5_4.l.v) T1_6.l T2_4.r T3_4.l T4_7.l T5_4.l ([0, 3271736050812197242, 4607567662561155618] ++ tail) = some tail from by
      intro tail
      rfl) suffix4943
  | decide +kernel

theorem ok_root_4_7_4_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_4.l.v).add T4_7.l.v).add T5_4.r.v) T1_6.l T2_4.r T3_4.l T4_7.l T5_4.r suffix4943 = some suffix5053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_4.l.v).add T4_7.l.v).add T5_4.r.v) T1_6.l T2_4.r T3_4.l T4_7.l T5_4.r ([0, 3119413522765716814, 9, 2678096158160592590, 4158943921508335614, 9, 3208869607729897470, 0, 5, 2588468162378866030, 5, 3380138035705290038, 3281753639592402894, 9, 5, 3074130858366475782, 2614843763733830130, 2210316100330068866, 5, 2372507414109887082, 5, 2353837278029159218, 5, 1567, 1567, 3353090951697406410, 3209917218838027258, 3163473282972261090, 3820283693059021858, 2975087632628849514, 0, 9, 9, 2327408986132848166, 9, 9, 9, 9, 2822571384415330302, 9, 9, 1607563962059832486, 9, 9, 1859237622103153910, 9, 9, 1587, 9, 9, 9, 2498537292755378174, 9, 9, 9, 3502238298204543362, 9, 2803449753180838890, 2371623513652993790, 2858249922363268238, 0, 21, 3816916103763623934, 21, 3789622021156134910, 21, 4608015275529780326, 1575, 21, 4483361904685481414, 4148683556203273310, 4239234762755022774, 4005619800431664502, 21, 4607961651308899910, 21, 4607627632644992750, 21, 0, 9, 9, 9, 3281295924769120254, 9, 9, 9, 9, 9, 9, 2308097012343506226, 9, 9, 9, 3317087656253411326, 9, 9, 9, 3501233262119611798, 9, 9, 9, 3969106087551913982, 9, 9, 9, 4527915339908934074, 9, 4139202517542117182, 3217077195181723646, 3465364864947330326] ++ tail) = some tail from by
      intro tail
      rfl) suffix5053
  | decide +kernel

theorem ok_root_4_7_4_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_4.l.v).add T4_7.r.v).add T5_4.l.v) T1_6.l T2_4.r T3_4.l T4_7.r T5_4.l suffix5053 = some suffix5053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_4.l.v).add T4_7.r.v).add T5_4.l.v) T1_6.l T2_4.r T3_4.l T4_7.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5053
  | decide +kernel

theorem ok_root_4_7_4_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_4.l.v).add T4_7.r.v).add T5_4.r.v) T1_6.l T2_4.r T3_4.l T4_7.r T5_4.r suffix5053 = some suffix5054 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_4.l.v).add T4_7.r.v).add T5_4.r.v) T1_6.l T2_4.r T3_4.l T4_7.r T5_4.r ([3492633161338382690] ++ tail) = some tail from by
      intro tail
      rfl) suffix5054
  | decide +kernel

theorem ok_root_4_7_4_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_4.r.v).add T4_7.l.v).add T5_4.l.v) T1_6.l T2_4.r T3_4.r T4_7.l T5_4.l suffix5054 = some suffix5054 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_4.r.v).add T4_7.l.v).add T5_4.l.v) T1_6.l T2_4.r T3_4.r T4_7.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5054
  | decide +kernel

theorem ok_root_4_7_4_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_4.r.v).add T4_7.l.v).add T5_4.r.v) T1_6.l T2_4.r T3_4.r T4_7.l T5_4.r suffix5054 = some suffix5055 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_4.r.v).add T4_7.l.v).add T5_4.r.v) T1_6.l T2_4.r T3_4.r T4_7.l T5_4.r ([2964124860705579006] ++ tail) = some tail from by
      intro tail
      rfl) suffix5055
  | decide +kernel

theorem ok_root_4_7_4_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_4.r.v).add T4_7.r.v).add T5_4.l.v) T1_6.l T2_4.r T3_4.r T4_7.r T5_4.l suffix5055 = some suffix5055 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_4.r.v).add T4_7.r.v).add T5_4.l.v) T1_6.l T2_4.r T3_4.r T4_7.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5055
  | decide +kernel

theorem ok_root_4_7_4_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_4.r.v).add T4_7.r.v).add T5_4.r.v) T1_6.l T2_4.r T3_4.r T4_7.r T5_4.r suffix5055 = some suffix5055 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_4.r.v).add T4_7.r.v).add T5_4.r.v) T1_6.l T2_4.r T3_4.r T4_7.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5055
  | decide +kernel

theorem ok_root_4_7_4_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_4.l.v).add T4_7.l.v).add T5_4.l.v) T1_6.r T2_4.l T3_4.l T4_7.l T5_4.l suffix5055 = some suffix5057 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_4.l.v).add T4_7.l.v).add T5_4.l.v) T1_6.r T2_4.l T3_4.l T4_7.l T5_4.l ([0, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5057
  | decide +kernel

theorem ok_root_4_7_4_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_4.l.v).add T4_7.l.v).add T5_4.r.v) T1_6.r T2_4.l T3_4.l T4_7.l T5_4.r suffix5057 = some suffix5061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_4.l.v).add T4_7.l.v).add T5_4.r.v) T1_6.r T2_4.l T3_4.l T4_7.l T5_4.r ([0, 1759574783873259290, 998866727721822578, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5061
  | decide +kernel

theorem ok_root_4_7_4_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_4.l.v).add T4_7.r.v).add T5_4.l.v) T1_6.r T2_4.l T3_4.l T4_7.r T5_4.l suffix5061 = some suffix5061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_4.l.v).add T4_7.r.v).add T5_4.l.v) T1_6.r T2_4.l T3_4.l T4_7.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5061
  | decide +kernel

theorem ok_root_4_7_4_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_4.l.v).add T4_7.r.v).add T5_4.r.v) T1_6.r T2_4.l T3_4.l T4_7.r T5_4.r suffix5061 = some suffix5061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_4.l.v).add T4_7.r.v).add T5_4.r.v) T1_6.r T2_4.l T3_4.l T4_7.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5061
  | decide +kernel

theorem ok_root_4_7_4_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_4.r.v).add T4_7.l.v).add T5_4.l.v) T1_6.r T2_4.l T3_4.r T4_7.l T5_4.l suffix5061 = some suffix5061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_4.r.v).add T4_7.l.v).add T5_4.l.v) T1_6.r T2_4.l T3_4.r T4_7.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5061
  | decide +kernel

theorem ok_root_4_7_4_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_4.r.v).add T4_7.l.v).add T5_4.r.v) T1_6.r T2_4.l T3_4.r T4_7.l T5_4.r suffix5061 = some suffix5061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_4.r.v).add T4_7.l.v).add T5_4.r.v) T1_6.r T2_4.l T3_4.r T4_7.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5061
  | decide +kernel

theorem ok_root_4_7_4_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_4.r.v).add T4_7.r.v).add T5_4.l.v) T1_6.r T2_4.l T3_4.r T4_7.r T5_4.l suffix5061 = some suffix5061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_4.r.v).add T4_7.r.v).add T5_4.l.v) T1_6.r T2_4.l T3_4.r T4_7.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5061
  | decide +kernel

theorem ok_root_4_7_4_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_4.r.v).add T4_7.r.v).add T5_4.r.v) T1_6.r T2_4.l T3_4.r T4_7.r T5_4.r suffix5061 = some suffix5061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_4.r.v).add T4_7.r.v).add T5_4.r.v) T1_6.r T2_4.l T3_4.r T4_7.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5061
  | decide +kernel

theorem ok_root_4_7_4_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_4.l.v).add T4_7.l.v).add T5_4.l.v) T1_6.r T2_4.r T3_4.l T4_7.l T5_4.l suffix5061 = some suffix5066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_4.l.v).add T4_7.l.v).add T5_4.l.v) T1_6.r T2_4.r T3_4.l T4_7.l T5_4.l ([0, 3518428411632751470, 3895621467070489738, 13, 3323664726921969814] ++ tail) = some tail from by
      intro tail
      rfl) suffix5066
  | decide +kernel

theorem ok_root_4_7_4_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_4.l.v).add T4_7.l.v).add T5_4.r.v) T1_6.r T2_4.r T3_4.l T4_7.l T5_4.r suffix5066 = some suffix5250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_4.l.v).add T4_7.l.v).add T5_4.r.v) T1_6.r T2_4.r T3_4.l T4_7.l T5_4.r ([0, 0, 2218413794558743994, 1435733484680795794, 13, 1814158998547887562, 13, 13, 13, 1567, 1567, 3370667096592618382, 2615126830521271578, 3072830477044815698, 1567, 3082295150097995450, 2749715361514395522, 13, 13, 2343186752331456518, 1668438523950842174, 13, 1975008753877344518, 13, 13, 13, 0, 774399134803798042, 9, 9, 9, 882265719046420914, 558278811420404330, 13, 13, 1587, 9, 9, 9, 1579, 1372558822096407146, 1994267798008355114, 9, 13, 332615251095827842, 13, 980232204405166830, 1007534512297981418, 1399242891593855630, 9, 1217124185243411030, 548291131263333898, 13, 13, 3299040655418893322, 2614809680750339834, 2631487513557997922, 0, 13, 13, 1993198344318491522, 981071810035195302, 13, 1490163388960422934, 13, 1525210839097810270, 13, 13, 13, 13, 2560626237886863714, 0, 1567, 1567, 4607550976999605118, 4230308955662083282, 4021721695039141778, 1567, 4391263666121479762, 4607850532822988762, 4057749640704280370, 4255907876770838658, 21, 4607497000088475386, 17, 4030728059624860058, 4562153210472474826, 3152659848524152838, 1567, 3171342818465931270, 2712569709163974662, 3215578122042557062, 1567, 3571363136966926358, 2991199391263695094, 3440757265075790638, 3251720574849774334, 3706470020963852622, 3526616533197385990, 3278627772585489610, 3607390991867110158, 0, 1587, 9, 9, 9, 1579, 2029358088723327674, 2992768477835356594, 9, 4031564321907366434, 9, 9, 9, 4039972622333025454, 2632136167234149194, 3914734373868194466, 9, 1752608337871966622, 1560913839770113634, 2055976376174809718, 9, 1837930439310603086, 1398599908893349546, 2208641779630191326, 1723087866381522442, 3359693607018571430, 2091792731377497866, 2712735704353338458, 9, 2855720560774608266, 2163437063712536450, 3171166576485331926, 2334855556255995578, 4328838847185527542, 3028383867073251074, 3404729356174092554, 0, 2963672016761154746, 2083181665393175974, 3433523391569599566, 2353740922591120414, 3072456199958961438, 2316788433844363262, 3073102832736410514, 2596548468537302670, 3949663291464183102, 3018777206348033598, 4607286091699326294, 3091354130651073686, 17, 3306325946505195518, 4318958977108164054, 3644536160787619838, 2234414333152627046, 1060329427213612930, 13, 1596759160147109522, 13, 1352359717038344530, 13, 13, 3017419139773884138, 2306624624877631626, 3413736486433785218, 2568339517588707202, 2567059434164349458, 17, 3017420259463825802, 4085178275504121586, 3270998417775421754, 2154237945709158678, 1479304930684777422, 13, 13, 13, 3089478094881091606, 2361024882562560998, 3324597463476867078, 2883803250572440174, 2864297667522610338, 2234075682990028298, 13, 2820238525527434370] ++ tail) = some tail from by
      intro tail
      rfl) suffix5250
  | decide +kernel

theorem ok_root_4_7_4_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_4.l.v).add T4_7.r.v).add T5_4.l.v) T1_6.r T2_4.r T3_4.l T4_7.r T5_4.l suffix5250 = some suffix5250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_4.l.v).add T4_7.r.v).add T5_4.l.v) T1_6.r T2_4.r T3_4.l T4_7.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5250
  | decide +kernel

theorem ok_root_4_7_4_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_4.l.v).add T4_7.r.v).add T5_4.r.v) T1_6.r T2_4.r T3_4.l T4_7.r T5_4.r suffix5250 = some suffix5251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_4.l.v).add T4_7.r.v).add T5_4.r.v) T1_6.r T2_4.r T3_4.l T4_7.r T5_4.r ([3460360768487474682] ++ tail) = some tail from by
      intro tail
      rfl) suffix5251
  | decide +kernel

theorem ok_root_4_7_4_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_4.r.v).add T4_7.l.v).add T5_4.l.v) T1_6.r T2_4.r T3_4.r T4_7.l T5_4.l suffix5251 = some suffix5251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_4.r.v).add T4_7.l.v).add T5_4.l.v) T1_6.r T2_4.r T3_4.r T4_7.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5251
  | decide +kernel

theorem ok_root_4_7_4_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_4.r.v).add T4_7.l.v).add T5_4.r.v) T1_6.r T2_4.r T3_4.r T4_7.l T5_4.r suffix5251 = some suffix5256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_4.r.v).add T4_7.l.v).add T5_4.r.v) T1_6.r T2_4.r T3_4.r T4_7.l T5_4.r ([0, 1749159977680903526, 2657132204065386038, 3252390575999597622, 2170743556466338010] ++ tail) = some tail from by
      intro tail
      rfl) suffix5256
  | decide +kernel

theorem ok_root_4_7_4_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_4.r.v).add T4_7.r.v).add T5_4.l.v) T1_6.r T2_4.r T3_4.r T4_7.r T5_4.l suffix5256 = some suffix5256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_4.r.v).add T4_7.r.v).add T5_4.l.v) T1_6.r T2_4.r T3_4.r T4_7.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5256
  | decide +kernel

theorem ok_root_4_7_4_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_4.r.v).add T4_7.r.v).add T5_4.r.v) T1_6.r T2_4.r T3_4.r T4_7.r T5_4.r suffix5256 = some suffix5257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_4.r.v).add T4_7.r.v).add T5_4.r.v) T1_6.r T2_4.r T3_4.r T4_7.r T5_4.r ([3279623279686601250] ++ tail) = some tail from by
      intro tail
      rfl) suffix5257
  | decide +kernel

theorem ok_root_4_7_4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_4.v).add T3_4.v).add T4_7.v).add T5_4.v) T1_6 T2_4 T3_4 T4_7 T5_4 suffix4930 = some suffix5257 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_6 T2_4 T3_4 T4_7 T5_4 suffix4931 = some suffix5257
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix5055)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4940)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4939)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4939)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4933)
            · exact ok_root_4_7_4_b0
            · exact ok_root_4_7_4_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4939)
            · exact ok_root_4_7_4_b2
            · exact ok_root_4_7_4_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4940)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4939)
            · exact ok_root_4_7_4_b4
            · exact ok_root_4_7_4_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4940)
            · exact ok_root_4_7_4_b6
            · exact ok_root_4_7_4_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5054)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5053)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4943)
            · exact ok_root_4_7_4_b8
            · exact ok_root_4_7_4_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5053)
            · exact ok_root_4_7_4_b10
            · exact ok_root_4_7_4_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5055)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5054)
            · exact ok_root_4_7_4_b12
            · exact ok_root_4_7_4_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5055)
            · exact ok_root_4_7_4_b14
            · exact ok_root_4_7_4_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix5061)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5061)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5061)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5057)
            · exact ok_root_4_7_4_b16
            · exact ok_root_4_7_4_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5061)
            · exact ok_root_4_7_4_b18
            · exact ok_root_4_7_4_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5061)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5061)
            · exact ok_root_4_7_4_b20
            · exact ok_root_4_7_4_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5061)
            · exact ok_root_4_7_4_b22
            · exact ok_root_4_7_4_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5251)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5250)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5066)
            · exact ok_root_4_7_4_b24
            · exact ok_root_4_7_4_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5250)
            · exact ok_root_4_7_4_b26
            · exact ok_root_4_7_4_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5256)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5251)
            · exact ok_root_4_7_4_b28
            · exact ok_root_4_7_4_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5256)
            · exact ok_root_4_7_4_b30
            · exact ok_root_4_7_4_b31

theorem ok_root_4_7_5 : run_root_4_7 T5_5 suffix5257 = some suffix5321 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_7 T5_5 ([0, 1876060522560621814, 1479647531331280894, 0, 9, 1795470482067336902, 9, 9, 2380225494824996302, 9, 9, 9, 9, 0, 1696153882541170686, 2298809047351128062, 1, 2758537265206165358, 9, 1542459855651155374, 2659203356074282126, 1389531360324176934, 700243707400646654, 0, 1696109909779286522, 9, 1191698509470780574, 9, 2002425521335126674, 2218025745655011746, 9, 9, 2037556640125414338, 9, 2479164546139687450, 9, 1160032626131965754, 565364477037144330, 1920551169658853170, 9, 1541704018717841618, 1362351054929459770, 2217613244111091562, 9, 1839723600293849970, 2632111045969848586, 0, 709549991190462462, 376784505787781014, 13, 1712532898468098046, 1335294229842521662, 2424726153489501454, 9, 1757300357535342590, 1132236586329124862, 1632418065932201982, 1216719563713727322, 708951426716372150, 13, 1587399472859187914, 1299080912438726094, 2523646946898291602, 2001721455936867330] ++ tail) = some tail from by
      intro tail
      rfl) suffix5321
  | decide +kernel

theorem ok_root_4_7_6 : run_root_4_7 T5_6 suffix5321 = some suffix5322 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_7 T5_6 ([1160014256555904438] ++ tail) = some tail from by
      intro tail
      rfl) suffix5322
  | decide +kernel

theorem ok_root_4_7_7 : run_root_4_7 T5_7 suffix5322 = some suffix5323 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_7 T5_7 ([62089267805114366] ++ tail) = some tail from by
      intro tail
      rfl) suffix5323
  | decide +kernel

theorem ok_root_4_7_8 : run_root_4_7 T5_8 suffix5323 = some suffix5324 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_7 T5_8 ([422815167099645950] ++ tail) = some tail from by
      intro tail
      rfl) suffix5324
  | decide +kernel

theorem ok_root_4_7_9 : run_root_4_7 T5_9 suffix5324 = some suffix5324 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_7 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5324
  | decide +kernel

theorem ok_root_4_7_10 : run_root_4_7 T5_10 suffix5324 = some suffix5324 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_7 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5324
  | decide +kernel

theorem ok_root_4_7_11 : run_root_4_7 T5_11 suffix5324 = some suffix5324 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_7 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5324
  | decide +kernel

theorem ok_root_4_7 : run_root_4 T4_7 suffix4929 = some suffix5324 := by
  have h12 : allH [] run_root_4_7 suffix5324 = some suffix5324 := rfl
  have h11 := prepend (f := run_root_4_7) ok_root_4_7_11 h12
  have h10 := prepend (f := run_root_4_7) ok_root_4_7_10 h11
  have h9 := prepend (f := run_root_4_7) ok_root_4_7_9 h10
  have h8 := prepend (f := run_root_4_7) ok_root_4_7_8 h9
  have h7 := prepend (f := run_root_4_7) ok_root_4_7_7 h8
  have h6 := prepend (f := run_root_4_7) ok_root_4_7_6 h7
  have h5 := prepend (f := run_root_4_7) ok_root_4_7_5 h6
  have h4 := prepend (f := run_root_4_7) ok_root_4_7_4 h5
  have h3 := prepend (f := run_root_4_7) ok_root_4_7_3 h4
  have h2 := prepend (f := run_root_4_7) ok_root_4_7_2 h3
  have h1 := prepend (f := run_root_4_7) ok_root_4_7_1 h2
  have h0 := prepend (f := run_root_4_7) ok_root_4_7_0 h1
  exact h0

theorem ok_root_4_8 : run_root_4 T4_8 suffix5324 = some suffix5326 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5326
  | decide +kernel

theorem ok_root_4_9 : run_root_4 T4_9 suffix5326 = some suffix5326 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5326
  | decide +kernel

theorem ok_root_4_10 : run_root_4 T4_10 suffix5326 = some suffix5326 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5326
  | decide +kernel

theorem ok_root_4_11 : run_root_4 T4_11 suffix5326 = some suffix5326 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5326
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix4192 = some suffix5326 := by
  have h12 : allH [] run_root_4 suffix5326 = some suffix5326 := rfl
  have h11 := prepend (f := run_root_4) ok_root_4_11 h12
  have h10 := prepend (f := run_root_4) ok_root_4_10 h11
  have h9 := prepend (f := run_root_4) ok_root_4_9 h10
  have h8 := prepend (f := run_root_4) ok_root_4_8 h9
  have h7 := prepend (f := run_root_4) ok_root_4_7 h8
  have h6 := prepend (f := run_root_4) ok_root_4_6 h7
  have h5 := prepend (f := run_root_4) ok_root_4_5 h6
  have h4 := prepend (f := run_root_4) ok_root_4_4 h5
  have h3 := prepend (f := run_root_4) ok_root_4_3 h4
  have h2 := prepend (f := run_root_4) ok_root_4_2 h3
  have h1 := prepend (f := run_root_4) ok_root_4_1 h2
  have h0 := prepend (f := run_root_4) ok_root_4_0 h1
  exact h0

theorem ok_root_5 : run_root T3_5 suffix5326 = some suffix5348 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([1, 1, 0, 0, 6943237044784414, 2882453292321972094, 0, 1946689224984797182, 1123264854545281022, 1594889767954534398, 789761090805231614, 1641126189426503350, 106075749435633662, 7857265988234798, 8607790911950758, 2803072734581235086, 1686918031225072942, 827816283114745854, 1134288563564462078, 4610894108536844318, 1, 3119080173956308998] ++ tail) = some tail from by
      intro tail
      rfl) suffix5348
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix5348 = some suffix5352 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([1, 13, 1596961437793083398, 1300295643001856174] ++ tail) = some tail from by
      intro tail
      rfl) suffix5352
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix5352 = some suffix5352 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5352
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix5352 = some suffix5354 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([5985233096812882, 428422505316214746] ++ tail) = some tail from by
      intro tail
      rfl) suffix5354
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix5354 = some suffix5356 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([6292924546107026, 635015067123125318] ++ tail) = some tail from by
      intro tail
      rfl) suffix5356
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix5356 = some suffix5366 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([0, 0, 0, 0, 0, 970739707849808170, 9, 5975540005121166, 1139417254445198934, 4906890474798854] ++ tail) = some tail from by
      intro tail
      rfl) suffix5366
  | decide +kernel

noncomputable def run_root_11 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_6.v).add T2_4.v).add T3_11.v).add v.v) T1_6 T2_4 T3_11 v L5

theorem ok_root_11_0 : run_root_11 T4_0 suffix5366 = some suffix5367 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_0 ([6432763095595466] ++ tail) = some tail from by
      intro tail
      rfl) suffix5367
  | decide +kernel

theorem ok_root_11_1 : run_root_11 T4_1 suffix5367 = some suffix5367 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5367
  | decide +kernel

theorem ok_root_11_2 : run_root_11 T4_2 suffix5367 = some suffix5367 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5367
  | decide +kernel

theorem ok_root_11_3 : run_root_11 T4_3 suffix5367 = some suffix5367 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5367
  | decide +kernel

theorem ok_root_11_4 : run_root_11 T4_4 suffix5367 = some suffix5367 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5367
  | decide +kernel

theorem ok_root_11_5 : run_root_11 T4_5 suffix5367 = some suffix5367 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5367
  | decide +kernel

theorem ok_root_11_6 : run_root_11 T4_6 suffix5367 = some suffix5367 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5367
  | decide +kernel

theorem ok_root_11_7 : run_root_11 T4_7 suffix5367 = some suffix5367 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5367
  | decide +kernel

theorem ok_root_11_8 : run_root_11 T4_8 suffix5367 = some suffix5367 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5367
  | decide +kernel

theorem ok_root_11_9 : run_root_11 T4_9 suffix5367 = some suffix5371 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_9 ([0, 5, 0, 2633129785227745866] ++ tail) = some tail from by
      intro tail
      rfl) suffix5371
  | decide +kernel

noncomputable def run_root_11_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_4.v).add T3_11.v).add T4_10.v).add v.v) T1_6 T2_4 T3_11 T4_10 v

theorem ok_root_11_10_0 : run_root_11_10 T5_0 suffix5371 = some suffix5374 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_10 T5_0 ([0, 2819258372881952646, 3261516531962318662] ++ tail) = some tail from by
      intro tail
      rfl) suffix5374
  | decide +kernel

theorem ok_root_11_10_1 : run_root_11_10 T5_1 suffix5374 = some suffix5374 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_10 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5374
  | decide +kernel

theorem ok_root_11_10_2 : run_root_11_10 T5_2 suffix5374 = some suffix5374 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_10 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5374
  | decide +kernel

theorem ok_root_11_10_3 : run_root_11_10 T5_3 suffix5374 = some suffix5374 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_10 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5374
  | decide +kernel

theorem ok_root_11_10_4 : run_root_11_10 T5_4 suffix5374 = some suffix5374 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_10 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5374
  | decide +kernel

theorem ok_root_11_10_5 : run_root_11_10 T5_5 suffix5374 = some suffix5374 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_10 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5374
  | decide +kernel

theorem ok_root_11_10_6 : run_root_11_10 T5_6 suffix5374 = some suffix5374 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_10 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5374
  | decide +kernel

theorem ok_root_11_10_7 : run_root_11_10 T5_7 suffix5374 = some suffix5374 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_10 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5374
  | decide +kernel

theorem ok_root_11_10_8 : run_root_11_10 T5_8 suffix5374 = some suffix5374 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_10 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5374
  | decide +kernel

theorem ok_root_11_10_9 : run_root_11_10 T5_9 suffix5374 = some suffix5374 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_10 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5374
  | decide +kernel


end MUB6Joint.Seed0Native.Slab06_04
