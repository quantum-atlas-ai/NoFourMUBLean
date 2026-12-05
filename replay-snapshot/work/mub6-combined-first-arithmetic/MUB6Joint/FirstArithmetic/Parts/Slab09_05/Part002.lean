import MUB6Joint.FirstArithmetic.Parts.Slab09_05.Part001

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab09_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_0_8_9_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.l.v).add T4_8.r.v).add T5_9.r.v) T1_9.r T2_5.r T3_0.l T4_8.r T5_9.r suffix1920 = some suffix1921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.l.v).add T4_8.r.v).add T5_9.r.v) T1_9.r T2_5.r T3_0.l T4_8.r T5_9.r ([4104996499590615038] ++ tail) = some tail from by
      intro tail
      rfl) suffix1921
  | decide +kernel

theorem ok_root_0_8_9_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.r.v).add T4_8.l.v).add T5_9.l.v) T1_9.r T2_5.r T3_0.r T4_8.l T5_9.l suffix1921 = some suffix1921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.r.v).add T4_8.l.v).add T5_9.l.v) T1_9.r T2_5.r T3_0.r T4_8.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1921
  | decide +kernel

theorem ok_root_0_8_9_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.r.v).add T4_8.l.v).add T5_9.r.v) T1_9.r T2_5.r T3_0.r T4_8.l T5_9.r suffix1921 = some suffix1921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.r.v).add T4_8.l.v).add T5_9.r.v) T1_9.r T2_5.r T3_0.r T4_8.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1921
  | decide +kernel

theorem ok_root_0_8_9_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.r.v).add T4_8.r.v).add T5_9.l.v) T1_9.r T2_5.r T3_0.r T4_8.r T5_9.l suffix1921 = some suffix1931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.r.v).add T4_8.r.v).add T5_9.l.v) T1_9.r T2_5.r T3_0.r T4_8.r T5_9.l ([0, 3425788566677711934, 3362315598652636582, 4609769032989370562, 3690798292337715922, 3780676547500133574, 4609091244016393082, 3645357452447017970, 3735350185667677510, 3573493329506138810] ++ tail) = some tail from by
      intro tail
      rfl) suffix1931
  | decide +kernel

theorem ok_root_0_8_9_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.r.v).add T4_8.r.v).add T5_9.r.v) T1_9.r T2_5.r T3_0.r T4_8.r T5_9.r suffix1931 = some suffix1932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.r.v).add T4_8.r.v).add T5_9.r.v) T1_9.r T2_5.r T3_0.r T4_8.r T5_9.r ([4258355762128170926] ++ tail) = some tail from by
      intro tail
      rfl) suffix1932
  | decide +kernel

theorem ok_root_0_8_9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_5.v).add T3_0.v).add T4_8.v).add T5_9.v) T1_9 T2_5 T3_0 T4_8 T5_9 suffix1546 = some suffix1932 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_9 T2_5 T3_0 T4_8 T5_9 suffix1547 = some suffix1932
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1559)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1549)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1549)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1548)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1548)
            · exact ok_root_0_8_9_b0
            · exact ok_root_0_8_9_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1549)
            · exact ok_root_0_8_9_b2
            · exact ok_root_0_8_9_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1549)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1549)
            · exact ok_root_0_8_9_b4
            · exact ok_root_0_8_9_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1549)
            · exact ok_root_0_8_9_b6
            · exact ok_root_0_8_9_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1558)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1550)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1550)
            · exact ok_root_0_8_9_b8
            · exact ok_root_0_8_9_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1558)
            · exact ok_root_0_8_9_b10
            · exact ok_root_0_8_9_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1558)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1558)
            · exact ok_root_0_8_9_b12
            · exact ok_root_0_8_9_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1559)
            · exact ok_root_0_8_9_b14
            · exact ok_root_0_8_9_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1573)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1572)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1562)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1562)
            · exact ok_root_0_8_9_b16
            · exact ok_root_0_8_9_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1571)
            · exact ok_root_0_8_9_b18
            · exact ok_root_0_8_9_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1572)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1572)
            · exact ok_root_0_8_9_b20
            · exact ok_root_0_8_9_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1573)
            · exact ok_root_0_8_9_b22
            · exact ok_root_0_8_9_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1921)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1581)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1581)
            · exact ok_root_0_8_9_b24
            · exact ok_root_0_8_9_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1920)
            · exact ok_root_0_8_9_b26
            · exact ok_root_0_8_9_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1921)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1921)
            · exact ok_root_0_8_9_b28
            · exact ok_root_0_8_9_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1931)
            · exact ok_root_0_8_9_b30
            · exact ok_root_0_8_9_b31

theorem ok_root_0_8_10 : run_root_0_8 T5_10 suffix1932 = some suffix1933 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_10 ([3600988547854159310] ++ tail) = some tail from by
      intro tail
      rfl) suffix1933
  | decide +kernel

theorem ok_root_0_8_11 : run_root_0_8 T5_11 suffix1933 = some suffix1933 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1933
  | decide +kernel

theorem ok_root_0_8 : run_root_0 T4_8 suffix6 = some suffix1933 := by
  have h12 : allH [] run_root_0_8 suffix1933 = some suffix1933 := rfl
  have h11 := prepend (f := run_root_0_8) ok_root_0_8_11 h12
  have h10 := prepend (f := run_root_0_8) ok_root_0_8_10 h11
  have h9 := prepend (f := run_root_0_8) ok_root_0_8_9 h10
  have h8 := prepend (f := run_root_0_8) ok_root_0_8_8 h9
  have h7 := prepend (f := run_root_0_8) ok_root_0_8_7 h8
  have h6 := prepend (f := run_root_0_8) ok_root_0_8_6 h7
  have h5 := prepend (f := run_root_0_8) ok_root_0_8_5 h6
  have h4 := prepend (f := run_root_0_8) ok_root_0_8_4 h5
  have h3 := prepend (f := run_root_0_8) ok_root_0_8_3 h4
  have h2 := prepend (f := run_root_0_8) ok_root_0_8_2 h3
  have h1 := prepend (f := run_root_0_8) ok_root_0_8_1 h2
  have h0 := prepend (f := run_root_0_8) ok_root_0_8_0 h1
  exact h0

noncomputable def run_root_0_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_5.v).add T3_0.v).add T4_9.v).add v.v) T1_9 T2_5 T3_0 T4_9 v

theorem ok_root_0_9_0 : run_root_0_9 T5_0 suffix1933 = some suffix1933 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1933
  | decide +kernel

theorem ok_root_0_9_1 : run_root_0_9 T5_1 suffix1933 = some suffix1933 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1933
  | decide +kernel

theorem ok_root_0_9_2 : run_root_0_9 T5_2 suffix1933 = some suffix1933 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1933
  | decide +kernel

theorem ok_root_0_9_3 : run_root_0_9 T5_3 suffix1933 = some suffix1933 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1933
  | decide +kernel

theorem ok_root_0_9_4 : run_root_0_9 T5_4 suffix1933 = some suffix1933 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1933
  | decide +kernel

theorem ok_root_0_9_5 : run_root_0_9 T5_5 suffix1933 = some suffix1933 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1933
  | decide +kernel

theorem ok_root_0_9_6 : run_root_0_9 T5_6 suffix1933 = some suffix1933 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1933
  | decide +kernel

theorem ok_root_0_9_7 : run_root_0_9 T5_7 suffix1933 = some suffix1934 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1934
  | decide +kernel

theorem ok_root_0_9_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.l.v).add T4_9.l.v).add T5_8.l.v) T1_9.l T2_5.l T3_0.l T4_9.l T5_8.l suffix1935 = some suffix1936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.l.v).add T4_9.l.v).add T5_8.l.v) T1_9.l T2_5.l T3_0.l T4_9.l T5_8.l ([8240370359379722] ++ tail) = some tail from by
      intro tail
      rfl) suffix1936
  | decide +kernel

theorem ok_root_0_9_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.l.v).add T4_9.l.v).add T5_8.r.v) T1_9.l T2_5.l T3_0.l T4_9.l T5_8.r suffix1936 = some suffix1939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.l.v).add T4_9.l.v).add T5_8.r.v) T1_9.l T2_5.l T3_0.l T4_9.l T5_8.r ([0, 8407264454010850, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1939
  | decide +kernel

theorem ok_root_0_9_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.l.v).add T4_9.r.v).add T5_8.l.v) T1_9.l T2_5.l T3_0.l T4_9.r T5_8.l suffix1939 = some suffix1939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.l.v).add T4_9.r.v).add T5_8.l.v) T1_9.l T2_5.l T3_0.l T4_9.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1939
  | decide +kernel

theorem ok_root_0_9_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.l.v).add T4_9.r.v).add T5_8.r.v) T1_9.l T2_5.l T3_0.l T4_9.r T5_8.r suffix1939 = some suffix1939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.l.v).add T4_9.r.v).add T5_8.r.v) T1_9.l T2_5.l T3_0.l T4_9.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1939
  | decide +kernel

theorem ok_root_0_9_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.r.v).add T4_9.l.v).add T5_8.l.v) T1_9.l T2_5.l T3_0.r T4_9.l T5_8.l suffix1939 = some suffix1939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.r.v).add T4_9.l.v).add T5_8.l.v) T1_9.l T2_5.l T3_0.r T4_9.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1939
  | decide +kernel

theorem ok_root_0_9_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.r.v).add T4_9.l.v).add T5_8.r.v) T1_9.l T2_5.l T3_0.r T4_9.l T5_8.r suffix1939 = some suffix1939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.r.v).add T4_9.l.v).add T5_8.r.v) T1_9.l T2_5.l T3_0.r T4_9.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1939
  | decide +kernel

theorem ok_root_0_9_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.r.v).add T4_9.r.v).add T5_8.l.v) T1_9.l T2_5.l T3_0.r T4_9.r T5_8.l suffix1939 = some suffix1939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.r.v).add T4_9.r.v).add T5_8.l.v) T1_9.l T2_5.l T3_0.r T4_9.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1939
  | decide +kernel

theorem ok_root_0_9_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.r.v).add T4_9.r.v).add T5_8.r.v) T1_9.l T2_5.l T3_0.r T4_9.r T5_8.r suffix1939 = some suffix1939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_0.r.v).add T4_9.r.v).add T5_8.r.v) T1_9.l T2_5.l T3_0.r T4_9.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1939
  | decide +kernel

theorem ok_root_0_9_8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.l.v).add T4_9.l.v).add T5_8.l.v) T1_9.l T2_5.r T3_0.l T4_9.l T5_8.l suffix1939 = some suffix1940 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.l.v).add T4_9.l.v).add T5_8.l.v) T1_9.l T2_5.r T3_0.l T4_9.l T5_8.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1940
  | decide +kernel

theorem ok_root_0_9_8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.l.v).add T4_9.l.v).add T5_8.r.v) T1_9.l T2_5.r T3_0.l T4_9.l T5_8.r suffix1940 = some suffix1948 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.l.v).add T4_9.l.v).add T5_8.r.v) T1_9.l T2_5.r T3_0.l T4_9.l T5_8.r ([0, 21, 8441864286903186, 8389053378357314, 8924944148540518, 8080898047577126, 21, 8449555786173758] ++ tail) = some tail from by
      intro tail
      rfl) suffix1948
  | decide +kernel

theorem ok_root_0_9_8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.l.v).add T4_9.r.v).add T5_8.l.v) T1_9.l T2_5.r T3_0.l T4_9.r T5_8.l suffix1948 = some suffix1948 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.l.v).add T4_9.r.v).add T5_8.l.v) T1_9.l T2_5.r T3_0.l T4_9.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1948
  | decide +kernel

theorem ok_root_0_9_8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.l.v).add T4_9.r.v).add T5_8.r.v) T1_9.l T2_5.r T3_0.l T4_9.r T5_8.r suffix1948 = some suffix1949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.l.v).add T4_9.r.v).add T5_8.r.v) T1_9.l T2_5.r T3_0.l T4_9.r T5_8.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1949
  | decide +kernel

theorem ok_root_0_9_8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.r.v).add T4_9.l.v).add T5_8.l.v) T1_9.l T2_5.r T3_0.r T4_9.l T5_8.l suffix1949 = some suffix1949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.r.v).add T4_9.l.v).add T5_8.l.v) T1_9.l T2_5.r T3_0.r T4_9.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1949
  | decide +kernel

theorem ok_root_0_9_8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.r.v).add T4_9.l.v).add T5_8.r.v) T1_9.l T2_5.r T3_0.r T4_9.l T5_8.r suffix1949 = some suffix1950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.r.v).add T4_9.l.v).add T5_8.r.v) T1_9.l T2_5.r T3_0.r T4_9.l T5_8.r ([8775078883023958] ++ tail) = some tail from by
      intro tail
      rfl) suffix1950
  | decide +kernel

theorem ok_root_0_9_8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.r.v).add T4_9.r.v).add T5_8.l.v) T1_9.l T2_5.r T3_0.r T4_9.r T5_8.l suffix1950 = some suffix1950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.r.v).add T4_9.r.v).add T5_8.l.v) T1_9.l T2_5.r T3_0.r T4_9.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1950
  | decide +kernel

theorem ok_root_0_9_8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.r.v).add T4_9.r.v).add T5_8.r.v) T1_9.l T2_5.r T3_0.r T4_9.r T5_8.r suffix1950 = some suffix1950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_0.r.v).add T4_9.r.v).add T5_8.r.v) T1_9.l T2_5.r T3_0.r T4_9.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1950
  | decide +kernel

theorem ok_root_0_9_8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.l.v).add T4_9.l.v).add T5_8.l.v) T1_9.r T2_5.l T3_0.l T4_9.l T5_8.l suffix1950 = some suffix1951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.l.v).add T4_9.l.v).add T5_8.l.v) T1_9.r T2_5.l T3_0.l T4_9.l T5_8.l ([8883623148167870] ++ tail) = some tail from by
      intro tail
      rfl) suffix1951
  | decide +kernel

theorem ok_root_0_9_8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.l.v).add T4_9.l.v).add T5_8.r.v) T1_9.r T2_5.l T3_0.l T4_9.l T5_8.r suffix1951 = some suffix1962 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.l.v).add T4_9.l.v).add T5_8.r.v) T1_9.r T2_5.l T3_0.l T4_9.l T5_8.r ([0, 8715853583726266, 954260414584068786, 306243505877181722, 1391610636316670634, 945051872262100290, 2101926703977732594, 1247444317665956262, 2768727702181493058, 936168176643098402, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1962
  | decide +kernel

theorem ok_root_0_9_8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.l.v).add T4_9.r.v).add T5_8.l.v) T1_9.r T2_5.l T3_0.l T4_9.r T5_8.l suffix1962 = some suffix1962 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.l.v).add T4_9.r.v).add T5_8.l.v) T1_9.r T2_5.l T3_0.l T4_9.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1962
  | decide +kernel

theorem ok_root_0_9_8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.l.v).add T4_9.r.v).add T5_8.r.v) T1_9.r T2_5.l T3_0.l T4_9.r T5_8.r suffix1962 = some suffix1963 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.l.v).add T4_9.r.v).add T5_8.r.v) T1_9.r T2_5.l T3_0.l T4_9.r T5_8.r ([342009624470285250] ++ tail) = some tail from by
      intro tail
      rfl) suffix1963
  | decide +kernel

theorem ok_root_0_9_8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.r.v).add T4_9.l.v).add T5_8.l.v) T1_9.r T2_5.l T3_0.r T4_9.l T5_8.l suffix1963 = some suffix1964 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.r.v).add T4_9.l.v).add T5_8.l.v) T1_9.r T2_5.l T3_0.r T4_9.l T5_8.l ([1300888803135250438] ++ tail) = some tail from by
      intro tail
      rfl) suffix1964
  | decide +kernel

theorem ok_root_0_9_8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.r.v).add T4_9.l.v).add T5_8.r.v) T1_9.r T2_5.l T3_0.r T4_9.l T5_8.r suffix1964 = some suffix1967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.r.v).add T4_9.l.v).add T5_8.r.v) T1_9.r T2_5.l T3_0.r T4_9.l T5_8.r ([0, 2274044536146231302, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1967
  | decide +kernel

theorem ok_root_0_9_8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.r.v).add T4_9.r.v).add T5_8.l.v) T1_9.r T2_5.l T3_0.r T4_9.r T5_8.l suffix1967 = some suffix1967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.r.v).add T4_9.r.v).add T5_8.l.v) T1_9.r T2_5.l T3_0.r T4_9.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1967
  | decide +kernel

theorem ok_root_0_9_8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.r.v).add T4_9.r.v).add T5_8.r.v) T1_9.r T2_5.l T3_0.r T4_9.r T5_8.r suffix1967 = some suffix1968 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_0.r.v).add T4_9.r.v).add T5_8.r.v) T1_9.r T2_5.l T3_0.r T4_9.r T5_8.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1968
  | decide +kernel

theorem ok_root_0_9_8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.l.v).add T4_9.l.v).add T5_8.l.v) T1_9.r T2_5.r T3_0.l T4_9.l T5_8.l suffix1968 = some suffix1978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.l.v).add T4_9.l.v).add T5_8.l.v) T1_9.r T2_5.r T3_0.l T4_9.l T5_8.l ([0, 21, 8266664371963018, 21, 7942167344411534, 62354841252265990, 7950996359611546, 7295246368490930, 7541424877101862, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1978
  | decide +kernel

theorem ok_root_0_9_8_b25_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_9.r.l T2_5.r.l T3_0.l.l T4_9.l.l T5_8.r.l suffix1979 = some suffix1995 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_9.r.l T2_5.r.l T3_0.l.l T4_9.l.l T5_8.r.l ([0, 21, 21, 8301513887008594, 21, 21, 21, 7933139221575754, 8170096972448938, 8284557431035650, 8091180165060970, 21, 7717372882761986, 21, 8046787999885290, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1995
  | decide +kernel

theorem ok_root_0_9_8_b25_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_9.r.l T2_5.r.l T3_0.l.l T4_9.l.l T5_8.r.r suffix1995 = some suffix2019 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_9.r.l T2_5.r.l T3_0.l.l T4_9.l.l T5_8.r.r ([0, 8134774531414746, 5, 8468536092543522, 8784996982988686, 7941028515068762, 143004993279041534, 8257197906897602, 116466432695246846, 21, 620337770301452286, 5, 5, 179544693762169842, 1552381398793437182, 35262666700234654, 1696144734194122750, 520828713944751318, 5, 412636962399199054, 8134851081682254, 1615044378970783742, 106928400883032062, 1722919775133257726] ++ tail) = some tail from by
      intro tail
      rfl) suffix2019
  | decide +kernel

theorem ok_root_0_9_8_b25_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_9.r.l T2_5.r.l T3_0.l.l T4_9.l.r T5_8.r.l suffix2019 = some suffix2020 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_9.r.l T2_5.r.l T3_0.l.l T4_9.l.r T5_8.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2020
  | decide +kernel

theorem ok_root_0_9_8_b25_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_9.r.l T2_5.r.l T3_0.l.l T4_9.l.r T5_8.r.r suffix2020 = some suffix2021 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_9.r.l T2_5.r.l T3_0.l.l T4_9.l.r T5_8.r.r ([143331099962687486] ++ tail) = some tail from by
      intro tail
      rfl) suffix2021
  | decide +kernel

theorem ok_root_0_9_8_b25_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_9.r.l T2_5.r.l T3_0.l.r T4_9.l.l T5_8.r.l suffix2021 = some suffix2043 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_9.r.l T2_5.r.l T3_0.l.r T4_9.l.l T5_8.r.l ([0, 17, 17, 21, 8424083421153058, 21, 17, 8460024269202278, 8723872112731522, 21, 8477778359396418, 17, 17, 17, 8275100115518554, 8450901146363546, 21, 8240009020467458, 8608956354585326, 8969234607146226, 21, 8696872829552578] ++ tail) = some tail from by
      intro tail
      rfl) suffix2043
  | decide +kernel

theorem ok_root_0_9_8_b25_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_9.r.l T2_5.r.l T3_0.l.r T4_9.l.l T5_8.r.r suffix2043 = some suffix2070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_9.r.l T2_5.r.l T3_0.l.r T4_9.l.l T5_8.r.r ([0, 17, 17, 8661216488606234, 171124361768464382, 8459171991170078, 719781372224352254, 17, 17, 17, 17, 315250017249192578, 1769103188328296446, 8952885716029206, 9, 17, 17, 17, 17, 8864032620104782, 1840645841759137790, 8521404837875702, 1903335957363134462, 729579846416386578, 2246065997992308110, 621256393624505774, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2070
  | decide +kernel

theorem ok_root_0_9_8_b25_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_9.r.l T2_5.r.l T3_0.l.r T4_9.l.r T5_8.r.l suffix2070 = some suffix2071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_9.r.l T2_5.r.l T3_0.l.r T4_9.l.r T5_8.r.l ([8222879852235194] ++ tail) = some tail from by
      intro tail
      rfl) suffix2071
  | decide +kernel

theorem ok_root_0_9_8_b25_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_9.r.l T2_5.r.l T3_0.l.r T4_9.l.r T5_8.r.r suffix2071 = some suffix2072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_9.r.l T2_5.r.l T3_0.l.r T4_9.l.r T5_8.r.r ([1151864203923910238] ++ tail) = some tail from by
      intro tail
      rfl) suffix2072
  | decide +kernel

theorem ok_root_0_9_8_b25_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_9.r.l T2_5.r.r T3_0.l.l T4_9.l.l T5_8.r.l suffix2072 = some suffix2080 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_9.r.l T2_5.r.r T3_0.l.l T4_9.l.l T5_8.r.l ([0, 21, 21, 21, 7822238452869338, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2080
  | decide +kernel

theorem ok_root_0_9_8_b25_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_9.r.l T2_5.r.r T3_0.l.l T4_9.l.l T5_8.r.r suffix2080 = some suffix2101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_9.r.l T2_5.r.r T3_0.l.l T4_9.l.l T5_8.r.r ([0, 21, 1, 8063460463651698, 359220758730657790, 21, 1, 21, 1, 79317517817880302, 1560403273058902014, 7760613317926542, 1695783407592886270, 295683357362139134, 1767726841102446590, 42980539623710718, 1, 7390807935209430, 1767576878322380798, 21, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2101
  | decide +kernel

theorem ok_root_0_9_8_b25_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_9.r.l T2_5.r.r T3_0.l.l T4_9.l.r T5_8.r.l suffix2101 = some suffix2101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_9.r.l T2_5.r.r T3_0.l.l T4_9.l.r T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2101
  | decide +kernel

theorem ok_root_0_9_8_b25_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_9.r.l T2_5.r.r T3_0.l.l T4_9.l.r T5_8.r.r suffix2101 = some suffix2102 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_9.r.l T2_5.r.r T3_0.l.l T4_9.l.r T5_8.r.r ([286790498274127870] ++ tail) = some tail from by
      intro tail
      rfl) suffix2102
  | decide +kernel

theorem ok_root_0_9_8_b25_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_9.r.l T2_5.r.r T3_0.l.r T4_9.l.l T5_8.r.l suffix2102 = some suffix2122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_9.r.l T2_5.r.r T3_0.l.r T4_9.l.l T5_8.r.l ([0, 21, 21, 8581760005416722, 21, 21, 21, 21, 8195548114847682, 21, 8415244680995866, 8678680036222562, 21, 8432723784657106, 21, 7957813018192114, 21, 21, 8396951597905874, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2122
  | decide +kernel

theorem ok_root_0_9_8_b25_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_9.r.l T2_5.r.r T3_0.l.r T4_9.l.l T5_8.r.r suffix2122 = some suffix2155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_9.r.l T2_5.r.r T3_0.l.r T4_9.l.l T5_8.r.r ([0, 8441073603185402, 467763665444392958, 21, 854559318662746110, 8941638671030882, 990321332052074102, 8704538616904822, 1062062824499617790, 8229739687283682, 710500554013011966, 21, 1, 8695090326649738, 1174520316130885294, 21, 1192319682287534078, 8414967952887286, 1039620560429395966, 278174037599858686, 1948107839044079614, 387305544332369006, 2272788275190992486, 548881710741438238, 2227488924407336582, 7983525502898102, 1984012924102217726, 520923931451133950, 1992914956611489790, 458835003405327926, 2299519378547416878, 638513611017773054, 2245300823798951702] ++ tail) = some tail from by
      intro tail
      rfl) suffix2155
  | decide +kernel

theorem ok_root_0_9_8_b25_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_9.r.l T2_5.r.r T3_0.l.r T4_9.l.r T5_8.r.l suffix2155 = some suffix2156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_9.r.l T2_5.r.r T3_0.l.r T4_9.l.r T5_8.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2156
  | decide +kernel

theorem ok_root_0_9_8_b25_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_9.r.l T2_5.r.r T3_0.l.r T4_9.l.r T5_8.r.r suffix2156 = some suffix2157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_9.r.l T2_5.r.r T3_0.l.r T4_9.l.r T5_8.r.r ([971293196001218518] ++ tail) = some tail from by
      intro tail
      rfl) suffix2157
  | decide +kernel

theorem ok_root_0_9_8_b25_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_9.r.r T2_5.r.l T3_0.l.l T4_9.l.l T5_8.r.l suffix2157 = some suffix2173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_9.r.r T2_5.r.l T3_0.l.l T4_9.l.l T5_8.r.l ([0, 1034037324339484754, 152110097895166758, 521278109731788442, 413007171702233602, 13, 754655800781183282, 61839935556965426, 7744564261574602, 13, 7507206228523874, 13, 13, 13, 1596345746746038170, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2173
  | decide +kernel

theorem ok_root_0_9_8_b25_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_9.r.r T2_5.r.l T3_0.l.l T4_9.l.l T5_8.r.r suffix2173 = some suffix2198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_9.r.r T2_5.r.l T3_0.l.l T4_9.l.l T5_8.r.r ([0, 5, 5, 1750109612046031778, 5, 1650898658473811614, 5, 1677427358484667566, 5, 1605290727913299654, 2375, 2722033286527901694, 1524507408813260798, 2568937235786080254, 13, 2776086271112518474, 5, 13, 5, 5, 5, 2811666535947443478, 3563463640504229886, 2667507469835575246, 3225908992325386238] ++ tail) = some tail from by
      intro tail
      rfl) suffix2198
  | decide +kernel

theorem ok_root_0_9_8_b25_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_9.r.r T2_5.r.l T3_0.l.l T4_9.l.r T5_8.r.l suffix2198 = some suffix2199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_9.r.r T2_5.r.l T3_0.l.l T4_9.l.r T5_8.r.l ([7806315645270666] ++ tail) = some tail from by
      intro tail
      rfl) suffix2199
  | decide +kernel

theorem ok_root_0_9_8_b25_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_9.r.r T2_5.r.l T3_0.l.l T4_9.l.r T5_8.r.r suffix2199 = some suffix2200 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_9.r.r T2_5.r.l T3_0.l.l T4_9.l.r T5_8.r.r ([1552012893934305278] ++ tail) = some tail from by
      intro tail
      rfl) suffix2200
  | decide +kernel

theorem ok_root_0_9_8_b25_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_9.r.r T2_5.r.l T3_0.l.r T4_9.l.l T5_8.r.l suffix2200 = some suffix2232 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_9.r.r T2_5.r.l T3_0.l.r T4_9.l.l T5_8.r.l ([0, 8513569970012326, 1089871020381373702, 8258602793247718, 8549568216750146, 494954500065501190, 792631973349884334, 8715608466260398, 432344470170748354, 8222968120943158, 2375, 8003211169940730, 8091604578625938, 71703864380104710, 2391, 8425002439598862, 297237124684834370, 1016559599627624454, 1876395755783672782, 13, 1417458404785340422, 2165307450391805958, 854812616359215110, 1966916347134305570, 638160448504668166, 2387, 13, 1313181918339581814, 1174219898627432454, 2387, 404408570380083206, 1651470858912261690] ++ tail) = some tail from by
      intro tail
      rfl) suffix2232
  | decide +kernel

theorem ok_root_0_9_8_b25_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_9.r.r T2_5.r.l T3_0.l.r T4_9.l.l T5_8.r.r suffix2232 = some suffix2265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_9.r.r T2_5.r.l T3_0.l.r T4_9.l.l T5_8.r.r ([0, 1652240276506287206, 2983831153402768958, 1786498961105485446, 9, 2202258594904692206, 9, 9, 9, 2375, 2375, 1696083547268476886, 2758307909658504998, 2375, 2375, 2391, 9, 2624688183409346086, 3591140190482091342, 2938409258612079926, 9, 2999383603643687846, 9, 9, 9, 2375, 2375, 1691625024065141102, 3280242007734636134, 2387, 2375, 1895175184316868446, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2265
  | decide +kernel

theorem ok_root_0_9_8_b25_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_9.r.r T2_5.r.l T3_0.l.r T4_9.l.r T5_8.r.l suffix2265 = some suffix2266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_9.r.r T2_5.r.l T3_0.l.r T4_9.l.r T5_8.r.l ([278308379353352450] ++ tail) = some tail from by
      intro tail
      rfl) suffix2266
  | decide +kernel

theorem ok_root_0_9_8_b25_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_9.r.r T2_5.r.l T3_0.l.r T4_9.l.r T5_8.r.r suffix2266 = some suffix2267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_9.r.r T2_5.r.l T3_0.l.r T4_9.l.r T5_8.r.r ([2335409658574883886] ++ tail) = some tail from by
      intro tail
      rfl) suffix2267
  | decide +kernel

theorem ok_root_0_9_8_b25_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_9.r.r T2_5.r.r T3_0.l.l T4_9.l.l T5_8.r.l suffix2267 = some suffix2288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_9.r.r T2_5.r.r T3_0.l.l T4_9.l.l T5_8.r.l ([0, 21, 394139115194423954, 7576592831333738, 2387, 21, 7154924413049966, 21, 6504031853812822, 21, 2383, 6820294887939470, 1559736124308462154, 610355981364999282, 1361701169403132242, 1307613992587582558, 1352073622449036302, 465932706695304690, 1059269501180435442, 6442845817469042, 1032335863436361414] ++ tail) = some tail from by
      intro tail
      rfl) suffix2288
  | decide +kernel

theorem ok_root_0_9_8_b25_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_9.r.r T2_5.r.r T3_0.l.l T4_9.l.l T5_8.r.r suffix2288 = some suffix2315 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_9.r.r T2_5.r.r T3_0.l.l T4_9.l.l T5_8.r.r ([0, 1505947516410011278, 2496422348824461310, 1496922741587238910, 1, 2375, 2694773842132389886, 1569243878476521470, 2559736273444212734, 1433537863827628030, 1, 2383, 2676565654740865022, 1614033223444303870, 2559568932987457534, 2514002110140390950, 5, 2883042509796179966, 3450697354415333374, 2595211917555965950, 3171689613036130302, 2513491885096599550, 3144197493702311934, 2756800278464094206, 3360484315226230782, 2540996777424723966, 3135524253312839678] ++ tail) = some tail from by
      intro tail
      rfl) suffix2315
  | decide +kernel

theorem ok_root_0_9_8_b25_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_9.r.r T2_5.r.r T3_0.l.l T4_9.l.r T5_8.r.l suffix2315 = some suffix2316 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_9.r.r T2_5.r.r T3_0.l.l T4_9.l.r T5_8.r.l ([7031769942797306] ++ tail) = some tail from by
      intro tail
      rfl) suffix2316
  | decide +kernel

theorem ok_root_0_9_8_b25_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_9.r.r T2_5.r.r T3_0.l.l T4_9.l.r T5_8.r.r suffix2316 = some suffix2317 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_9.r.r T2_5.r.r T3_0.l.l T4_9.l.r T5_8.r.r ([1659298261000097790] ++ tail) = some tail from by
      intro tail
      rfl) suffix2317
  | decide +kernel

theorem ok_root_0_9_8_b25_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_9.r.r T2_5.r.r T3_0.l.r T4_9.l.l T5_8.r.l suffix2317 = some suffix2350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_9.r.r T2_5.r.r T3_0.l.r T4_9.l.l T5_8.r.l ([0, 7941200986014662, 2387, 21, 2415, 8398082218197422, 2391, 8152031489901690, 2415, 7681458434975050, 2383, 21, 2415, 8098740077036422, 2407, 21, 2415, 2387, 2387, 7269643959125082, 2387, 2411, 2387, 7884837476483366, 2415, 2411, 2387, 6890965182244450, 2415, 2411, 2407, 7426963831120830, 2411] ++ tail) = some tail from by
      intro tail
      rfl) suffix2350
  | decide +kernel

theorem ok_root_0_9_8_b25_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_9.r.r T2_5.r.r T3_0.l.r T4_9.l.l T5_8.r.r suffix2350 = some suffix2383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_9.r.r T2_5.r.r T3_0.l.r T4_9.l.l T5_8.r.r ([0, 2375, 2375, 2415, 2758087792584863654, 2391, 2375, 2415, 2857395296259124646, 2383, 2383, 2383, 2766883679490838526, 2383, 2383, 2415, 2875233609699585574, 2387, 2375, 2387, 3271032309362077406, 2387, 2375, 2415, 3262315011810413870, 2383, 2383, 2415, 3270829827424104270, 2407, 2419, 2415, 3271154930679082406] ++ tail) = some tail from by
      intro tail
      rfl) suffix2383
  | decide +kernel

theorem ok_root_0_9_8_b25_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_9.r.r T2_5.r.r T3_0.l.r T4_9.l.r T5_8.r.l suffix2383 = some suffix2399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_9.r.r T2_5.r.r T3_0.l.r T4_9.l.r T5_8.r.l ([0, 21, 21, 8029124000804030, 21, 21, 13, 1141218299272539846, 7594711533774170, 1524533641410300990, 1587460658962894206, 21, 1077780395494690814, 7224841885706034, 1370988676542795302, 1452062180028976846] ++ tail) = some tail from by
      intro tail
      rfl) suffix2399
  | decide +kernel

theorem ok_root_0_9_8_b25_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_9.r.r T2_5.r.r T3_0.l.r T4_9.l.r T5_8.r.r suffix2399 = some suffix2426 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_9.r.r T2_5.r.r T3_0.l.r T4_9.l.r T5_8.r.r ([0, 1776637703502950398, 2622997473259253654, 2074103470329630182, 9, 9, 9, 1785424725739048958, 2631828596034932726, 2046870551584722614, 2740134588770094654, 2001781933371625166, 9, 2622628801856114582, 3072970699960930054, 9, 2740073686133534006, 9, 9, 9, 2586379844914499582, 3081801831326527326, 2928776218199084894, 2721847992413154798, 3100079820569316830, 2577785641024933438, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2426
  | decide +kernel

theorem ok_root_0_9_8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.l.v).add T4_9.l.v).add T5_8.r.v) T1_9.r T2_5.r T3_0.l T4_9.l T5_8.r suffix1978 = some suffix2426 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_9.r T2_5.r T3_0.l T4_9.l T5_8.r suffix1979 = some suffix2426
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2157)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2072)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2021)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2019)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1995)
            · exact ok_root_0_9_8_b25_b0
            · exact ok_root_0_9_8_b25_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2020)
            · exact ok_root_0_9_8_b25_b2
            · exact ok_root_0_9_8_b25_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2070)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2043)
            · exact ok_root_0_9_8_b25_b4
            · exact ok_root_0_9_8_b25_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2071)
            · exact ok_root_0_9_8_b25_b6
            · exact ok_root_0_9_8_b25_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2102)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2101)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2080)
            · exact ok_root_0_9_8_b25_b8
            · exact ok_root_0_9_8_b25_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2101)
            · exact ok_root_0_9_8_b25_b10
            · exact ok_root_0_9_8_b25_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2155)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2122)
            · exact ok_root_0_9_8_b25_b12
            · exact ok_root_0_9_8_b25_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2156)
            · exact ok_root_0_9_8_b25_b14
            · exact ok_root_0_9_8_b25_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2267)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2200)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2198)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2173)
            · exact ok_root_0_9_8_b25_b16
            · exact ok_root_0_9_8_b25_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2199)
            · exact ok_root_0_9_8_b25_b18
            · exact ok_root_0_9_8_b25_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2265)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2232)
            · exact ok_root_0_9_8_b25_b20
            · exact ok_root_0_9_8_b25_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2266)
            · exact ok_root_0_9_8_b25_b22
            · exact ok_root_0_9_8_b25_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2317)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2315)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2288)
            · exact ok_root_0_9_8_b25_b24
            · exact ok_root_0_9_8_b25_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2316)
            · exact ok_root_0_9_8_b25_b26
            · exact ok_root_0_9_8_b25_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2383)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2350)
            · exact ok_root_0_9_8_b25_b28
            · exact ok_root_0_9_8_b25_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2399)
            · exact ok_root_0_9_8_b25_b30
            · exact ok_root_0_9_8_b25_b31


end MUB6Joint.Seed0Native.Slab09_05
