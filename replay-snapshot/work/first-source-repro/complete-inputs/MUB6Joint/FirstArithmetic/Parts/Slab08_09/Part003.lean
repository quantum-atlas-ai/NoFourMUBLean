import MUB6Joint.FirstArithmetic.Parts.Slab08_09.Part002

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab08_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_8_6_5_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_8.r.v).add T4_6.l.v).add T5_5.r.v) T1_8.r T2_9.r T3_8.r T4_6.l T5_5.r suffix3226 = some suffix3226 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_8.r.v).add T4_6.l.v).add T5_5.r.v) T1_8.r T2_9.r T3_8.r T4_6.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3226
  | decide +kernel

theorem ok_root_8_6_5_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_8.r.v).add T4_6.r.v).add T5_5.l.v) T1_8.r T2_9.r T3_8.r T4_6.r T5_5.l suffix3226 = some suffix3227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_8.r.v).add T4_6.r.v).add T5_5.l.v) T1_8.r T2_9.r T3_8.r T4_6.r T5_5.l ([1089868647063775002] ++ tail) = some tail from by
      intro tail
      rfl) suffix3227
  | decide +kernel

theorem ok_root_8_6_5_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_8.r.v).add T4_6.r.v).add T5_5.r.v) T1_8.r T2_9.r T3_8.r T4_6.r T5_5.r suffix3227 = some suffix3228 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_8.r.v).add T4_6.r.v).add T5_5.r.v) T1_8.r T2_9.r T3_8.r T4_6.r T5_5.r ([99076668074822210] ++ tail) = some tail from by
      intro tail
      rfl) suffix3228
  | decide +kernel

theorem ok_root_8_6_5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_8.v).add T2_9.v).add T3_8.v).add T4_6.v).add T5_5.v) T1_8 T2_9 T3_8 T4_6 T5_5 suffix2761 = some suffix3228 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_8 T2_9 T3_8 T4_6 T5_5 suffix2762 = some suffix3228
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2790)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2772)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2772)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2763)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2763)
            · exact ok_root_8_6_5_b0
            · exact ok_root_8_6_5_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2768)
            · exact ok_root_8_6_5_b2
            · exact ok_root_8_6_5_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2772)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2772)
            · exact ok_root_8_6_5_b4
            · exact ok_root_8_6_5_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2772)
            · exact ok_root_8_6_5_b6
            · exact ok_root_8_6_5_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2790)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2774)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2773)
            · exact ok_root_8_6_5_b8
            · exact ok_root_8_6_5_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2782)
            · exact ok_root_8_6_5_b10
            · exact ok_root_8_6_5_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2790)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2790)
            · exact ok_root_8_6_5_b12
            · exact ok_root_8_6_5_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2790)
            · exact ok_root_8_6_5_b14
            · exact ok_root_8_6_5_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2928)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2927)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2792)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2791)
            · exact ok_root_8_6_5_b16
            · exact ok_root_8_6_5_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2857)
            · exact ok_root_8_6_5_b18
            · exact ok_root_8_6_5_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2927)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2927)
            · exact ok_root_8_6_5_b20
            · exact ok_root_8_6_5_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2927)
            · exact ok_root_8_6_5_b22
            · exact ok_root_8_6_5_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3226)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2930)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2929)
            · exact ok_root_8_6_5_b24
            · exact ok_root_8_6_5_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3070)
            · exact ok_root_8_6_5_b26
            · exact ok_root_8_6_5_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3226)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3226)
            · exact ok_root_8_6_5_b28
            · exact ok_root_8_6_5_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3227)
            · exact ok_root_8_6_5_b30
            · exact ok_root_8_6_5_b31

theorem ok_root_8_6_6 : run_root_8_6 T5_6 suffix3228 = some suffix3233 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_6 ([0, 2670172857168743542, 8265064929836086, 306242352709372738, 8846371136801506] ++ tail) = some tail from by
      intro tail
      rfl) suffix3233
  | decide +kernel

theorem ok_root_8_6_7 : run_root_8_6 T5_7 suffix3233 = some suffix3233 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3233
  | decide +kernel

theorem ok_root_8_6_8 : run_root_8_6 T5_8 suffix3233 = some suffix3233 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3233
  | decide +kernel

theorem ok_root_8_6_9 : run_root_8_6 T5_9 suffix3233 = some suffix3233 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3233
  | decide +kernel

theorem ok_root_8_6_10 : run_root_8_6 T5_10 suffix3233 = some suffix3233 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3233
  | decide +kernel

theorem ok_root_8_6_11 : run_root_8_6 T5_11 suffix3233 = some suffix3233 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3233
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix2756 = some suffix3233 := by
  have h12 : allH [] run_root_8_6 suffix3233 = some suffix3233 := rfl
  have h11 := prepend (f := run_root_8_6) ok_root_8_6_11 h12
  have h10 := prepend (f := run_root_8_6) ok_root_8_6_10 h11
  have h9 := prepend (f := run_root_8_6) ok_root_8_6_9 h10
  have h8 := prepend (f := run_root_8_6) ok_root_8_6_8 h9
  have h7 := prepend (f := run_root_8_6) ok_root_8_6_7 h8
  have h6 := prepend (f := run_root_8_6) ok_root_8_6_6 h7
  have h5 := prepend (f := run_root_8_6) ok_root_8_6_5 h6
  have h4 := prepend (f := run_root_8_6) ok_root_8_6_4 h5
  have h3 := prepend (f := run_root_8_6) ok_root_8_6_3 h4
  have h2 := prepend (f := run_root_8_6) ok_root_8_6_2 h3
  have h1 := prepend (f := run_root_8_6) ok_root_8_6_1 h2
  have h0 := prepend (f := run_root_8_6) ok_root_8_6_0 h1
  exact h0

noncomputable def run_root_8_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_8.v).add T2_9.v).add T3_8.v).add T4_7.v).add v.v) T1_8 T2_9 T3_8 T4_7 v

theorem ok_root_8_7_0 : run_root_8_7 T5_0 suffix3233 = some suffix3233 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3233
  | decide +kernel

theorem ok_root_8_7_1 : run_root_8_7 T5_1 suffix3233 = some suffix3233 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3233
  | decide +kernel

theorem ok_root_8_7_2 : run_root_8_7 T5_2 suffix3233 = some suffix3233 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3233
  | decide +kernel

theorem ok_root_8_7_3 : run_root_8_7 T5_3 suffix3233 = some suffix3234 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_3 ([2641488148076434674] ++ tail) = some tail from by
      intro tail
      rfl) suffix3234
  | decide +kernel

theorem ok_root_8_7_4 : run_root_8_7 T5_4 suffix3234 = some suffix3237 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_4 ([0, 3037901093255254662, 3056399409496461878] ++ tail) = some tail from by
      intro tail
      rfl) suffix3237
  | decide +kernel

theorem ok_root_8_7_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_8.l T2_9.l T3_8.l T4_7.l T5_5.l suffix3238 = some suffix3244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_8.l T2_9.l T3_8.l T4_7.l T5_5.l ([0, 3510327218722499218, 3491697763974913814, 4609663603745068330, 3934237329560828418, 3271840212719770830] ++ tail) = some tail from by
      intro tail
      rfl) suffix3244
  | decide +kernel

theorem ok_root_8_7_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.r.v) T1_8.l T2_9.l T3_8.l T4_7.l T5_5.r suffix3244 = some suffix3250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.r.v) T1_8.l T2_9.l T3_8.l T4_7.l T5_5.r ([0, 2686291631549656422, 1, 2858017755126975942, 1, 2434249682760613886] ++ tail) = some tail from by
      intro tail
      rfl) suffix3250
  | decide +kernel

theorem ok_root_8_7_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_8.l T2_9.l T3_8.l T4_7.r T5_5.l suffix3250 = some suffix3251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_8.l T2_9.l T3_8.l T4_7.r T5_5.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3251
  | decide +kernel

theorem ok_root_8_7_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_8.l T2_9.l T3_8.l T4_7.r T5_5.r suffix3251 = some suffix3252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_8.l T2_9.l T3_8.l T4_7.r T5_5.r ([2154411758990032894] ++ tail) = some tail from by
      intro tail
      rfl) suffix3252
  | decide +kernel

theorem ok_root_8_7_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_8.l T2_9.l T3_8.r T4_7.l T5_5.l suffix3252 = some suffix3252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_8.l T2_9.l T3_8.r T4_7.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3252
  | decide +kernel

theorem ok_root_8_7_5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_8.l T2_9.l T3_8.r T4_7.l T5_5.r suffix3252 = some suffix3252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_8.l T2_9.l T3_8.r T4_7.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3252
  | decide +kernel

theorem ok_root_8_7_5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_8.r.v).add T4_7.r.v).add T5_5.l.v) T1_8.l T2_9.l T3_8.r T4_7.r T5_5.l suffix3252 = some suffix3252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_8.r.v).add T4_7.r.v).add T5_5.l.v) T1_8.l T2_9.l T3_8.r T4_7.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3252
  | decide +kernel

theorem ok_root_8_7_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_8.l T2_9.l T3_8.r T4_7.r T5_5.r suffix3252 = some suffix3252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_8.l T2_9.l T3_8.r T4_7.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3252
  | decide +kernel

theorem ok_root_8_7_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_8.l T2_9.r T3_8.l T4_7.l T5_5.l suffix3252 = some suffix3257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_8.l T2_9.r T3_8.l T4_7.l T5_5.l ([0, 5, 4250338641378810170, 5, 3665179836558612514] ++ tail) = some tail from by
      intro tail
      rfl) suffix3257
  | decide +kernel

theorem ok_root_8_7_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_8.l.v).add T4_7.l.v).add T5_5.r.v) T1_8.l T2_9.r T3_8.l T4_7.l T5_5.r suffix3257 = some suffix3267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_8.l.v).add T4_7.l.v).add T5_5.r.v) T1_8.l T2_9.r T3_8.l T4_7.l T5_5.r ([0, 3030346410484473838, 2012137825840918526, 2290803675645804542, 1, 1859982554913226670, 2724674862752284214, 1967366652485725798, 2084320622418075638, 1597694135804096494] ++ tail) = some tail from by
      intro tail
      rfl) suffix3267
  | decide +kernel

theorem ok_root_8_7_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_8.l T2_9.r T3_8.l T4_7.r T5_5.l suffix3267 = some suffix3267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_8.l T2_9.r T3_8.l T4_7.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3267
  | decide +kernel

theorem ok_root_8_7_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_8.l T2_9.r T3_8.l T4_7.r T5_5.r suffix3267 = some suffix3268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_8.l T2_9.r T3_8.l T4_7.r T5_5.r ([1786023612742901542] ++ tail) = some tail from by
      intro tail
      rfl) suffix3268
  | decide +kernel

theorem ok_root_8_7_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_8.l T2_9.r T3_8.r T4_7.l T5_5.l suffix3268 = some suffix3268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_8.l T2_9.r T3_8.r T4_7.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3268
  | decide +kernel

theorem ok_root_8_7_5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_8.l T2_9.r T3_8.r T4_7.l T5_5.r suffix3268 = some suffix3268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_8.l T2_9.r T3_8.r T4_7.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3268
  | decide +kernel

theorem ok_root_8_7_5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_8.r.v).add T4_7.r.v).add T5_5.l.v) T1_8.l T2_9.r T3_8.r T4_7.r T5_5.l suffix3268 = some suffix3268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_8.r.v).add T4_7.r.v).add T5_5.l.v) T1_8.l T2_9.r T3_8.r T4_7.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3268
  | decide +kernel

theorem ok_root_8_7_5_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_8.l T2_9.r T3_8.r T4_7.r T5_5.r suffix3268 = some suffix3268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_8.l T2_9.r T3_8.r T4_7.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3268
  | decide +kernel

theorem ok_root_8_7_5_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_8.r T2_9.l T3_8.l T4_7.l T5_5.l suffix3268 = some suffix3405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_8.r T2_9.l T3_8.l T4_7.l T5_5.l ([0, 9, 0, 9, 2849160090724207010, 9, 2866849034143325374, 9, 1876400164178438602, 9, 1551288706378906974, 2009377294992285526, 3916057442827686558, 0, 4186887656628130758, 3029594346813057298, 4141535559350793530, 3065473610534829126, 13, 2381863293946960966, 4394290888617317046, 2155, 4069671831269807290, 2175, 3746489226229716130, 2625251144695880058, 5, 2408973290417691506, 3520170984098083542, 2159, 3452212983588303938, 2175, 9, 1571611142567647778, 9, 1265006492486999206, 3709568635145654702, 2159, 3619145443121853230, 2175, 3111447147292300222, 1706860272301914466, 2867787274186134962, 1427268428086909858, 5, 0, 5, 2839599995743640982, 5, 5, 2803914589605993614, 5, 5, 3370673879633630738, 2175, 5, 2063883211947122294, 1489321067485863222, 3316929939944510890, 2179, 5, 2073391899837734270, 5, 1561598795483978870, 5, 1098540646597139606, 1399152944636501214, 0, 286411006528096450, 6168711066299378, 9, 9, 9, 5127812848041326, 2515492040944087270, 0, 2767982697146073550, 2159, 2686443567664755510, 2175, 135104561131944378, 8309846298737686, 2930367576587235470, 2159, 2812843664911725070, 2183, 2345809573979771614, 540428943745652954, 2201325551141000346, 8749916994239394, 9, 2183, 9, 2183, 9, 9, 2074649261702848518, 2183, 1912098240217108686, 2183, 9, 8477435365771290, 9, 7967820097841610, 2253765130183513322, 0, 2739898129334777010, 5550196658323166, 2802517923120289450, 1049963234456673918, 9, 250726596267220398, 898532931130105278, 2776278924416521266, 2183, 2775874600020481610, 1149680142591860102, 2227771485387232890, 467198599789288646, 5, 979923248298859806, 1920164661245186950, 5915319744072434, 2162765759875487058, 753086298613410714, 7216145086913418, 6645112004427078, 1956510486979752542, 2183, 2199212371002594562, 834568906047732522, 1516247442188670322, 7524171341560658, 1812957449221576426, 7023481183141126, 8213664126417562, 7673627747122406] ++ tail) = some tail from by
      intro tail
      rfl) suffix3405
  | decide +kernel

theorem ok_root_8_7_5_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.r.v) T1_8.r T2_9.l T3_8.l T4_7.l T5_5.r suffix3405 = some suffix3548 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.r.v) T1_8.r T2_9.l T3_8.l T4_7.l T5_5.r ([0, 816651596826886142, 520228525604147198, 1163355812376514558, 1, 0, 1822726402632158774, 1142481183593328638, 1588100207379755006, 1, 13, 13, 1255735091235119102, 1, 2155, 1165236796232314878, 2175, 1142288523934609406, 1553499985554894318, 13, 1238037506466562046, 1, 2159, 403636526714048510, 2175, 520326123761274878, 107906266991955966, 179164300456407038, 359273329390292990, 304821518592856062, 2159, 421906131903336446, 2175, 529562132864577534, 315248115031822118, 197407504532041726, 332586146126204926, 314039926957920254, 511854927826800638, 0, 1, 1, 1, 1623927703148310526, 1, 1, 1, 2175, 1, 1, 646937044568862718, 1, 1, 2175, 691349092711854078, 1150294515082571774, 1, 602191456577200126, 1, 1, 1, 26525724723826686, 8142203178127278, 449007703114252286, 1, 5837414478863498, 21, 5949408446992046, 6309798566031054, 21, 7066065525140966, 0, 2159, 7083038130024134, 2175, 6722870661648262, 8028043559734582, 21, 7593212312727102, 7347041397264118, 2159, 7303051881377486, 2159, 6942875835641734, 8292063587872022, 7848075018341982, 7848436247858726, 7531845065436926, 21, 21, 2183, 21, 21, 21, 21, 21, 2159, 21, 2159, 6811278234881486, 21, 21, 8041989728799722, 21, 7320876406426974, 0, 2175, 141479393643286526, 528182611443019774, 1, 7197886208421750, 7048343492464582, 285972883167121406, 1, 2175, 132700978484097022, 483463403098583038, 420623736192962558, 7461897629880158, 7250730756755398, 241227269405691902, 1, 6204842299207078, 6310145837952662, 5642441975508766, 5923495576121254, 6995962616319350, 21, 6618147144027806, 6609148735090454, 2183, 6512524495548062, 5967983064911622, 6161041421741982, 7207154571947366, 7066296397131326, 6864506266717838, 6811497361477398, 6802576882249390, 7848496612486214, 21, 7444503356198310, 7400367903690182] ++ tail) = some tail from by
      intro tail
      rfl) suffix3548
  | decide +kernel

theorem ok_root_8_7_5_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_8.r T2_9.l T3_8.l T4_7.r T5_5.l suffix3548 = some suffix3554 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_8.r T2_9.l T3_8.l T4_7.r T5_5.l ([0, 2046300057958882590, 1004751316695784958, 5, 1086735301134589142, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3554
  | decide +kernel

theorem ok_root_8_7_5_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_8.r T2_9.l T3_8.l T4_7.r T5_5.r suffix3554 = some suffix3562 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_8.r T2_9.l T3_8.l T4_7.r T5_5.r ([0, 1, 1334722468489322494, 392595597134196734, 240137614954127358, 1, 7031795619463046, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3562
  | decide +kernel

theorem ok_root_8_7_5_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_8.r T2_9.l T3_8.r T4_7.l T5_5.l suffix3562 = some suffix3562 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_8.r T2_9.l T3_8.r T4_7.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3562
  | decide +kernel

theorem ok_root_8_7_5_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_8.r T2_9.l T3_8.r T4_7.l T5_5.r suffix3562 = some suffix3563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_8.r T2_9.l T3_8.r T4_7.l T5_5.r ([7813243730275638] ++ tail) = some tail from by
      intro tail
      rfl) suffix3563
  | decide +kernel

theorem ok_root_8_7_5_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_8.r.v).add T4_7.r.v).add T5_5.l.v) T1_8.r T2_9.l T3_8.r T4_7.r T5_5.l suffix3563 = some suffix3563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_8.r.v).add T4_7.r.v).add T5_5.l.v) T1_8.r T2_9.l T3_8.r T4_7.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3563
  | decide +kernel

theorem ok_root_8_7_5_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_8.r T2_9.l T3_8.r T4_7.r T5_5.r suffix3563 = some suffix3564 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_8.r T2_9.l T3_8.r T4_7.r T5_5.r ([7392203823497070] ++ tail) = some tail from by
      intro tail
      rfl) suffix3564
  | decide +kernel

theorem ok_root_8_7_5_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_8.r T2_9.r T3_8.l T4_7.l T5_5.l suffix3564 = some suffix3778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_8.r T2_9.r T3_8.l T4_7.l T5_5.l ([0, 3745501902939361766, 0, 4583693027897250174, 2155, 3934696174384059490, 2179, 3647384135489557594, 2661623169647122714, 2372988954610768578, 4358548810352300398, 2187, 5, 2187, 5, 2589566142272174226, 5, 3880982781383438422, 2167, 3529276112540537582, 2179, 3138601029889692462, 1787925597830715578, 2822821955642594674, 1499396845779032786, 3800041596955832326, 2167, 3407828808043074254, 2187, 3048503099724403478, 1796933307884501042, 5, 1517446875026823730, 5, 0, 2723114065340668850, 5, 3236094068123506010, 2179, 2037767890299526318, 1579776196323843026, 5, 2179, 5, 5, 1292337150842378938, 5, 3435079498897297974, 0, 4133395732348539246, 3256029166516049498, 5, 2732961514540505314, 5, 17, 5, 5, 3066825866731329010, 5, 17, 3655997215392002054, 2187, 3272835485973615294, 2187, 17, 17, 5, 1508448875331983786, 3529967163685285894, 2238287582456820978, 5, 1877419606679754730, 5, 17, 5, 0, 5, 5, 1840673979644254810, 5, 5, 5, 1355467414308919706, 2552137040779358214, 0, 2993602998334869510, 2167, 2894243079038963934, 2183, 2400160907641565646, 774616553492265010, 2228435375804650602, 207084600017558226, 2966687279793967110, 2167, 2840393663425548534, 2167, 2400196486856970662, 909724971499640762, 2210482815957472330, 396271346310453786, 2191874990676205574, 2171, 1984455193290780678, 2183, 1499529759141720254, 8759193633941410, 1390960132464055046, 8223147112143226, 2255031144473948166, 2167, 2047725670435745798, 2167, 1553740432431763502, 8997040122918698, 1481093890600604422, 8452124476922154, 2272351334315332778, 0, 2740558140624868350, 2179, 5, 1226777897570835590, 5, 602513502619311106, 5, 2686770194700833758, 2179, 5, 1290241708440918962, 5, 692744052180786026, 5, 2010923203928551990, 2183, 2208597801938523346, 925019130343381682, 1579473870216238402, 7805852233267986, 5, 16373882399235254, 2047242271606256230, 416552176795371886, 2190900062488458434, 997393383503575626, 1615634737219507490, 8056772569217738, 5, 160744199837219870, 1634172026690212954, 8706751730407906, 5, 197207707978046450, 2525568767711383558, 0, 2921735146791563270, 2167, 2768485838856655126, 2167, 2364132874514338230, 990790151070848858, 2183505456113128498, 531397262014683522, 2876787377517867014, 1229482249389773822, 2696547189370392886, 981177785823516482, 17, 17, 5, 621469524901763346, 2291156891571474438, 170820124504286150, 2065933763086651398, 440178482791585570, 1616791127552225350, 198157299478214354, 1526174056032768782, 8654735037479138, 2309255033181237254, 567048930522551286, 2075103853031903238, 665468415129900770, 17, 17, 1562238200393503518, 8839736248907922, 2272755997153957010, 0, 2614915065165386694, 1034380954501904866, 5, 1335594363845376770, 746910616106572514, 5, 1151650466489497930, 5, 5, 2056469372863640222, 745877899525945570, 13, 13, 1624752016263746834, 8285711270951554, 314051304886475658, 13, 13, 13, 5, 26485033674119738, 5, 1733357041784722466, 135107050396375346, 386605362943367978] ++ tail) = some tail from by
      intro tail
      rfl) suffix3778
  | decide +kernel

theorem ok_root_8_7_5_b25_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_5.r.l.v) T1_8.r.l T2_9.r.l T3_8.l.l T4_7.l.l T5_5.r.l suffix3779 = some suffix3812 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_5.r.l.v) T1_8.r.l T2_9.r.l T3_8.l.l T4_7.l.l T5_5.r.l ([0, 2155, 1151959325453996030, 2155, 1106471039050641406, 1535723373379706294, 900373164026695678, 1166288058883588094, 881866901500243966, 2155, 1089137950876241918, 2155, 1034624825846206462, 1544731104975412478, 828518189093138430, 1125896859018534774, 809985495379922942, 2155, 404138255620395006, 2155, 493753426889576446, 531421403674799630, 170606015000006654, 242831104708329470, 278200434699284478, 2155, 341330062297280510, 2155, 430923191853035518, 657522678320704822, 98768623662567422, 108048966138634238, 215343794249945086] ++ tail) = some tail from by
      intro tail
      rfl) suffix3812
  | decide +kernel

theorem ok_root_8_7_5_b25_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_5.r.r.v) T1_8.r.l T2_9.r.l T3_8.l.l T4_7.l.l T5_5.r.r suffix3812 = some suffix3813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_5.r.r.v) T1_8.r.l T2_9.r.l T3_8.l.l T4_7.l.l T5_5.r.r ([404433190722383870] ++ tail) = some tail from by
      intro tail
      rfl) suffix3813
  | decide +kernel

theorem ok_root_8_7_5_b25_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_5.r.l.v) T1_8.r.l T2_9.r.l T3_8.l.l T4_7.l.r T5_5.r.l suffix3813 = some suffix3842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_5.r.l.v) T1_8.r.l T2_9.r.l T3_8.l.l T4_7.l.r T5_5.r.l ([0, 1552160654764244990, 1, 1, 1255709917785366526, 1, 1, 1453380881989001214, 1097315018927157246, 5, 1, 5, 1, 2179, 655540352402296830, 1078536194088865790, 1, 530402383642796030, 439965378527481854, 818153784966029310, 1, 2179, 592692482263617534, 979747543649828862, 781553636086624254, 413581789773815806, 377091111557550078, 5, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3842
  | decide +kernel

theorem ok_root_8_7_5_b25_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_5.r.r.v) T1_8.r.l T2_9.r.l T3_8.l.l T4_7.l.r T5_5.r.r suffix3842 = some suffix3843 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_5.r.r.v) T1_8.r.l T2_9.r.l T3_8.l.l T4_7.l.r T5_5.r.r ([619872358321737726] ++ tail) = some tail from by
      intro tail
      rfl) suffix3843
  | decide +kernel

theorem ok_root_8_7_5_b25_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_5.r.l.v) T1_8.r.l T2_9.r.l T3_8.l.r T4_7.l.l T5_5.r.l suffix3843 = some suffix3844 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_5.r.l.v) T1_8.r.l T2_9.r.l T3_8.l.r T4_7.l.l T5_5.r.l ([54040654678720262] ++ tail) = some tail from by
      intro tail
      rfl) suffix3844
  | decide +kernel

theorem ok_root_8_7_5_b25_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_5.r.r.v) T1_8.r.l T2_9.r.l T3_8.l.r T4_7.l.l T5_5.r.r suffix3844 = some suffix3845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_5.r.r.v) T1_8.r.l T2_9.r.l T3_8.l.r T4_7.l.l T5_5.r.r ([8547312529559374] ++ tail) = some tail from by
      intro tail
      rfl) suffix3845
  | decide +kernel

theorem ok_root_8_7_5_b25_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_5.r.l.v) T1_8.r.l T2_9.r.l T3_8.l.r T4_7.l.r T5_5.r.l suffix3845 = some suffix3846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_5.r.l.v) T1_8.r.l T2_9.r.l T3_8.l.r T4_7.l.r T5_5.r.l ([251390819884638206] ++ tail) = some tail from by
      intro tail
      rfl) suffix3846
  | decide +kernel

theorem ok_root_8_7_5_b25_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_5.r.r.v) T1_8.r.l T2_9.r.l T3_8.l.r T4_7.l.r T5_5.r.r suffix3846 = some suffix3847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_5.r.r.v) T1_8.r.l T2_9.r.l T3_8.l.r T4_7.l.r T5_5.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3847
  | decide +kernel

theorem ok_root_8_7_5_b25_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_5.r.l.v) T1_8.r.l T2_9.r.r T3_8.l.l T4_7.l.l T5_5.r.l suffix3847 = some suffix3880 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_5.r.l.v) T1_8.r.l T2_9.r.r T3_8.l.l T4_7.l.l T5_5.r.l ([0, 1742890136184519974, 999303847616540670, 1265271888197238782, 953749474685685758, 17, 756601740305256398, 1116890166351789734, 711073746920984574, 1715869165284072502, 9, 1166430774694879078, 9, 17, 17, 5, 603154833575423998, 2163, 242506343378956286, 2187, 350078601239900158, 720573536750533774, 8899301746544630, 198156572336684822, 125448015368966142, 729581739991731278, 9, 134931504324870014, 9, 17, 17, 288228942669200958, 26553859104452606] ++ tail) = some tail from by
      intro tail
      rfl) suffix3880
  | decide +kernel

theorem ok_root_8_7_5_b25_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_5.r.r.v) T1_8.r.l T2_9.r.r T3_8.l.l T4_7.l.l T5_5.r.r suffix3880 = some suffix3881 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_5.r.r.v) T1_8.r.l T2_9.r.r T3_8.l.l T4_7.l.l T5_5.r.r ([620932029103402646] ++ tail) = some tail from by
      intro tail
      rfl) suffix3881
  | decide +kernel

theorem ok_root_8_7_5_b25_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_5.r.l.v) T1_8.r.l T2_9.r.r T3_8.l.l T4_7.l.r T5_5.r.l suffix3881 = some suffix3904 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_5.r.l.v) T1_8.r.l T2_9.r.r T3_8.l.l T4_7.l.r T5_5.r.l ([0, 1318567991428317182, 1007436806462443518, 5, 5, 791751907265957886, 1165762722647064574, 9, 548193739085840382, 511839035478265854, 853946138771628030, 709698545235152894, 269730853574598654, 305205281633505278, 5, 512058826536833022, 386403248389119998, 9, 728135954980265982, 9, 5, 215300672341733374, 422154174312181758] ++ tail) = some tail from by
      intro tail
      rfl) suffix3904
  | decide +kernel

theorem ok_root_8_7_5_b25_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_5.r.r.v) T1_8.r.l T2_9.r.r T3_8.l.l T4_7.l.r T5_5.r.r suffix3904 = some suffix3905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_5.r.r.v) T1_8.r.l T2_9.r.r T3_8.l.l T4_7.l.r T5_5.r.r ([485297009206947838] ++ tail) = some tail from by
      intro tail
      rfl) suffix3905
  | decide +kernel

theorem ok_root_8_7_5_b25_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_5.r.l.v) T1_8.r.l T2_9.r.r T3_8.l.r T4_7.l.l T5_5.r.l suffix3905 = some suffix3906 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_5.r.l.v) T1_8.r.l T2_9.r.r T3_8.l.r T4_7.l.l T5_5.r.l ([369293358269275454] ++ tail) = some tail from by
      intro tail
      rfl) suffix3906
  | decide +kernel

theorem ok_root_8_7_5_b25_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_5.r.r.v) T1_8.r.l T2_9.r.r T3_8.l.r T4_7.l.l T5_5.r.r suffix3906 = some suffix3907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_5.r.r.v) T1_8.r.l T2_9.r.r T3_8.l.r T4_7.l.l T5_5.r.r ([8873342964125390] ++ tail) = some tail from by
      intro tail
      rfl) suffix3907
  | decide +kernel

theorem ok_root_8_7_5_b25_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_5.r.l.v) T1_8.r.l T2_9.r.r T3_8.l.r T4_7.l.r T5_5.r.l suffix3907 = some suffix3908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_5.r.l.v) T1_8.r.l T2_9.r.r T3_8.l.r T4_7.l.r T5_5.r.l ([80756007801724870] ++ tail) = some tail from by
      intro tail
      rfl) suffix3908
  | decide +kernel

theorem ok_root_8_7_5_b25_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_5.r.r.v) T1_8.r.l T2_9.r.r T3_8.l.r T4_7.l.r T5_5.r.r suffix3908 = some suffix3909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_5.r.r.v) T1_8.r.l T2_9.r.r T3_8.l.r T4_7.l.r T5_5.r.r ([8363856838594502] ++ tail) = some tail from by
      intro tail
      rfl) suffix3909
  | decide +kernel

theorem ok_root_8_7_5_b25_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_5.r.l.v) T1_8.r.r T2_9.r.l T3_8.l.l T4_7.l.l T5_5.r.l suffix3909 = some suffix3942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_5.r.l.v) T1_8.r.r T2_9.r.l T3_8.l.l T4_7.l.l T5_5.r.l ([0, 2159, 7514346836512454, 2159, 7162941126586230, 8521002306342110, 8019761839599190, 8569832283487482, 7707904180195054, 2167, 7716897234013854, 2167, 7365457197920078, 8714842535292054, 8169509967900214, 8675634319371110, 7857626559672014, 2159, 7268485959339278, 2159, 6987320157203910, 8011430198389602, 21, 8794329943227322, 7453152624364934, 2167, 7435783319833854, 2167, 7163383558532534, 8178770537884466, 7840043186146526, 8478117518715254, 7594018802273654] ++ tail) = some tail from by
      intro tail
      rfl) suffix3942
  | decide +kernel

theorem ok_root_8_7_5_b25_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_5.r.r.v) T1_8.r.r T2_9.r.l T3_8.l.l T4_7.l.l T5_5.r.r suffix3942 = some suffix3943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_5.r.r.v) T1_8.r.r T2_9.r.l T3_8.l.l T4_7.l.l T5_5.r.r ([7760981197573438] ++ tail) = some tail from by
      intro tail
      rfl) suffix3943
  | decide +kernel

theorem ok_root_8_7_5_b25_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_5.r.l.v) T1_8.r.r T2_9.r.l T3_8.l.l T4_7.l.r T5_5.r.l suffix3943 = some suffix3976 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_5.r.l.v) T1_8.r.r T2_9.r.l T3_8.l.l T4_7.l.r T5_5.r.l ([0, 2179, 105908224932368382, 402724271112425470, 384823749043548158, 7708376986447654, 7435568784666542, 169442530110103550, 187289549038841854, 2179, 61101111517458430, 303961987460845566, 331009397735993342, 7906503609593566, 7602857580400518, 79643448122826750, 133431217303924734, 2183, 6706141432434326, 6275949148139222, 6389816948330382, 7400797282807118, 7233507904441910, 7102103664504430, 6987496363495174, 2183, 6899775544979078, 78641466374164078, 6618609654787958, 7585656793935150, 7374365500812838, 7313329963101758, 7163512557956846] ++ tail) = some tail from by
      intro tail
      rfl) suffix3976
  | decide +kernel

theorem ok_root_8_7_5_b25_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_5.r.r.v) T1_8.r.r T2_9.r.l T3_8.l.l T4_7.l.r T5_5.r.r suffix3976 = some suffix3977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_5.r.r.v) T1_8.r.r T2_9.r.l T3_8.l.l T4_7.l.r T5_5.r.r ([7277801654537846] ++ tail) = some tail from by
      intro tail
      rfl) suffix3977
  | decide +kernel

theorem ok_root_8_7_5_b25_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_5.r.l.v) T1_8.r.r T2_9.r.l T3_8.l.r T4_7.l.l T5_5.r.l suffix3977 = some suffix4006 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_5.r.l.v) T1_8.r.r T2_9.r.l T3_8.l.r T4_7.l.l T5_5.r.l ([0, 8890154988367102, 8362569250967062, 8494811679157726, 8072676045950614, 21, 17, 8477115860872694, 8618188733427110, 8187196894457470, 17, 17, 17, 8415697979223630, 21, 21, 8073020096097406, 21, 21, 21, 21, 8477511500950418, 21, 8196328464460894, 7888421881957718, 17, 17, 17, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix4006
  | decide +kernel

theorem ok_root_8_7_5_b25_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_5.r.r.v) T1_8.r.r T2_9.r.l T3_8.l.r T4_7.l.l T5_5.r.r suffix4006 = some suffix4007 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_5.r.r.v) T1_8.r.r T2_9.r.l T3_8.l.r T4_7.l.l T5_5.r.r ([8020225863666870] ++ tail) = some tail from by
      intro tail
      rfl) suffix4007
  | decide +kernel

theorem ok_root_8_7_5_b25_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_5.r.l.v) T1_8.r.r T2_9.r.l T3_8.l.r T4_7.l.r T5_5.r.l suffix4007 = some suffix4008 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_5.r.l.v) T1_8.r.r T2_9.r.l T3_8.l.r T4_7.l.r T5_5.r.l ([7796621602516310] ++ tail) = some tail from by
      intro tail
      rfl) suffix4008
  | decide +kernel

theorem ok_root_8_7_5_b25_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_5.r.r.v) T1_8.r.r T2_9.r.l T3_8.l.r T4_7.l.r T5_5.r.r suffix4008 = some suffix4009 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_5.r.r.v) T1_8.r.r T2_9.r.l T3_8.l.r T4_7.l.r T5_5.r.r ([7682057301503390] ++ tail) = some tail from by
      intro tail
      rfl) suffix4009
  | decide +kernel

theorem ok_root_8_7_5_b25_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_5.r.l.v) T1_8.r.r T2_9.r.r T3_8.l.l T4_7.l.l T5_5.r.l suffix4009 = some suffix4042 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_5.r.l.v) T1_8.r.r T2_9.r.r T3_8.l.l T4_7.l.l T5_5.r.l ([0, 2163, 7897500357013094, 2167, 7559181479571230, 8864736658869310, 8301708872404486, 8407752004218214, 7985375890656926, 8672282576145290, 8073705450270246, 8109650399808806, 7735326476865254, 17, 17, 8548759882444054, 8099931098893934, 2167, 7594310361296094, 2167, 7330663760129438, 8319748368108290, 7958970662702278, 7994563400051718, 7717309986581862, 8100674354907698, 7752841697709246, 7727055065787306, 7489156467019142, 17, 8073508703644838, 8135498297396194, 7831813671996750] ++ tail) = some tail from by
      intro tail
      rfl) suffix4042
  | decide +kernel

theorem ok_root_8_7_5_b25_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_5.r.r.v) T1_8.r.r T2_9.r.r T3_8.l.l T4_7.l.l T5_5.r.r suffix4042 = some suffix4043 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_5.r.r.v) T1_8.r.r T2_9.r.r T3_8.l.l T4_7.l.l T5_5.r.r ([8187926179564838] ++ tail) = some tail from by
      intro tail
      rfl) suffix4043
  | decide +kernel

theorem ok_root_8_7_5_b25_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_5.r.l.v) T1_8.r.r T2_9.r.r T3_8.l.l T4_7.l.r T5_5.r.l suffix4043 = some suffix4076 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_5.r.l.v) T1_8.r.r T2_9.r.r T3_8.l.l T4_7.l.r T5_5.r.l ([0, 7463257897201414, 7269228136599542, 277248450277502886, 268170280757448702, 8091457576443526, 7752562800996182, 7823580293922774, 70565716366446590, 16734563062656662, 9, 412593933543075518, 9, 8250010417077814, 7884671548976926, 5, 7691423647690742, 7199392622349590, 7084622171213414, 196007735426797022, 6829818790285142, 7744149509213438, 7515218806402574, 7506981272301070, 7321945160511190, 7428254065011934, 7260672712805966, 13, 9, 7889439511817430, 7647288916454902, 7691819329580510, 7471581686812334] ++ tail) = some tail from by
      intro tail
      rfl) suffix4076
  | decide +kernel

theorem ok_root_8_7_5_b25_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_5.r.r.v) T1_8.r.r T2_9.r.r T3_8.l.l T4_7.l.r T5_5.r.r suffix4076 = some suffix4077 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_5.r.r.v) T1_8.r.r T2_9.r.r T3_8.l.l T4_7.l.r T5_5.r.r ([7709041687744078] ++ tail) = some tail from by
      intro tail
      rfl) suffix4077
  | decide +kernel

theorem ok_root_8_7_5_b25_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_5.r.l.v) T1_8.r.r T2_9.r.r T3_8.l.r T4_7.l.l T5_5.r.l suffix4077 = some suffix4078 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_5.r.l.v) T1_8.r.r T2_9.r.r T3_8.l.r T4_7.l.l T5_5.r.l ([8478086556683178] ++ tail) = some tail from by
      intro tail
      rfl) suffix4078
  | decide +kernel

theorem ok_root_8_7_5_b25_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_5.r.r.v) T1_8.r.r T2_9.r.r T3_8.l.r T4_7.l.l T5_5.r.r suffix4078 = some suffix4079 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_5.r.r.v) T1_8.r.r T2_9.r.r T3_8.l.r T4_7.l.l T5_5.r.r ([8284391761341582] ++ tail) = some tail from by
      intro tail
      rfl) suffix4079
  | decide +kernel

theorem ok_root_8_7_5_b25_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_5.r.l.v) T1_8.r.r T2_9.r.r T3_8.l.r T4_7.l.r T5_5.r.l suffix4079 = some suffix4080 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_5.r.l.v) T1_8.r.r T2_9.r.r T3_8.l.r T4_7.l.r T5_5.r.l ([8100339879181582] ++ tail) = some tail from by
      intro tail
      rfl) suffix4080
  | decide +kernel

theorem ok_root_8_7_5_b25_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_5.r.r.v) T1_8.r.r T2_9.r.r T3_8.l.r T4_7.l.r T5_5.r.r suffix4080 = some suffix4081 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_5.r.r.v) T1_8.r.r T2_9.r.r T3_8.l.r T4_7.l.r T5_5.r.r ([7941765065092462] ++ tail) = some tail from by
      intro tail
      rfl) suffix4081
  | decide +kernel


end MUB6Joint.Seed0Native.Slab08_09
