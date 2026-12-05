import MUB6Joint.FirstArithmetic.Parts.Slab10_06.Part002

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab10_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_6_9_11_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_6.r.v).add T4_9.r.v).add T5_11.l.v) T1_10.r T2_6.r T3_6.r T4_9.r T5_11.l suffix2473 = some suffix2473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_6.r.v).add T4_9.r.v).add T5_11.l.v) T1_10.r T2_6.r T3_6.r T4_9.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2473
  | decide +kernel

theorem ok_root_6_9_11_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_6.r.v).add T4_9.r.v).add T5_11.r.v) T1_10.r T2_6.r T3_6.r T4_9.r T5_11.r suffix2473 = some suffix2474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_6.r.v).add T4_9.r.v).add T5_11.r.v) T1_10.r T2_6.r T3_6.r T4_9.r T5_11.r ([3056610362076358842] ++ tail) = some tail from by
      intro tail
      rfl) suffix2474
  | decide +kernel

theorem ok_root_6_9_11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_6.v).add T3_6.v).add T4_9.v).add T5_11.v) T1_10 T2_6 T3_6 T4_9 T5_11 suffix1503 = some suffix2474 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_10 T2_6 T3_6 T4_9 T5_11 suffix1504 = some suffix2474
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2399)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1610)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1506)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1506)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1505)
            · exact ok_root_6_9_11_b0
            · exact ok_root_6_9_11_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1506)
            · exact ok_root_6_9_11_b2
            · exact ok_root_6_9_11_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1608)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1575)
            · exact ok_root_6_9_11_b4
            · exact ok_root_6_9_11_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1609)
            · exact ok_root_6_9_11_b6
            · exact ok_root_6_9_11_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1615)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1614)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1613)
            · exact ok_root_6_9_11_b8
            · exact ok_root_6_9_11_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1614)
            · exact ok_root_6_9_11_b10
            · exact ok_root_6_9_11_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2397)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1780)
            · exact ok_root_6_9_11_b12
            · exact ok_root_6_9_11_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2398)
            · exact ok_root_6_9_11_b14
            · exact ok_root_6_9_11_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2402)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2399)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2399)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2399)
            · exact ok_root_6_9_11_b16
            · exact ok_root_6_9_11_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2399)
            · exact ok_root_6_9_11_b18
            · exact ok_root_6_9_11_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2402)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2401)
            · exact ok_root_6_9_11_b20
            · exact ok_root_6_9_11_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2402)
            · exact ok_root_6_9_11_b22
            · exact ok_root_6_9_11_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2402)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2402)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2402)
            · exact ok_root_6_9_11_b24
            · exact ok_root_6_9_11_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2402)
            · exact ok_root_6_9_11_b26
            · exact ok_root_6_9_11_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2473)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2405)
            · exact ok_root_6_9_11_b28
            · exact ok_root_6_9_11_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2473)
            · exact ok_root_6_9_11_b30
            · exact ok_root_6_9_11_b31

theorem ok_root_6_9 : run_root_6 T4_9 suffix1333 = some suffix2474 := by
  have h12 : allH [] run_root_6_9 suffix2474 = some suffix2474 := rfl
  have h11 := prepend (f := run_root_6_9) ok_root_6_9_11 h12
  have h10 := prepend (f := run_root_6_9) ok_root_6_9_10 h11
  have h9 := prepend (f := run_root_6_9) ok_root_6_9_9 h10
  have h8 := prepend (f := run_root_6_9) ok_root_6_9_8 h9
  have h7 := prepend (f := run_root_6_9) ok_root_6_9_7 h8
  have h6 := prepend (f := run_root_6_9) ok_root_6_9_6 h7
  have h5 := prepend (f := run_root_6_9) ok_root_6_9_5 h6
  have h4 := prepend (f := run_root_6_9) ok_root_6_9_4 h5
  have h3 := prepend (f := run_root_6_9) ok_root_6_9_3 h4
  have h2 := prepend (f := run_root_6_9) ok_root_6_9_2 h3
  have h1 := prepend (f := run_root_6_9) ok_root_6_9_1 h2
  have h0 := prepend (f := run_root_6_9) ok_root_6_9_0 h1
  exact h0

theorem ok_root_6_10 : run_root_6 T4_10 suffix2474 = some suffix2476 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_10 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2476
  | decide +kernel

theorem ok_root_6_11 : run_root_6 T4_11 suffix2476 = some suffix2476 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2476
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix725 = some suffix2476 := by
  have h12 : allH [] run_root_6 suffix2476 = some suffix2476 := rfl
  have h11 := prepend (f := run_root_6) ok_root_6_11 h12
  have h10 := prepend (f := run_root_6) ok_root_6_10 h11
  have h9 := prepend (f := run_root_6) ok_root_6_9 h10
  have h8 := prepend (f := run_root_6) ok_root_6_8 h9
  have h7 := prepend (f := run_root_6) ok_root_6_7 h8
  have h6 := prepend (f := run_root_6) ok_root_6_6 h7
  have h5 := prepend (f := run_root_6) ok_root_6_5 h6
  have h4 := prepend (f := run_root_6) ok_root_6_4 h5
  have h3 := prepend (f := run_root_6) ok_root_6_3 h4
  have h2 := prepend (f := run_root_6) ok_root_6_2 h3
  have h1 := prepend (f := run_root_6) ok_root_6_1 h2
  have h0 := prepend (f := run_root_6) ok_root_6_0 h1
  exact h0

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_10.v).add T2_6.v).add T3_7.v).add v.v) T1_10 T2_6 T3_7 v L5

theorem ok_root_7_0 : run_root_7 T4_0 suffix2476 = some suffix2476 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2476
  | decide +kernel

theorem ok_root_7_1 : run_root_7 T4_1 suffix2476 = some suffix2476 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2476
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix2476 = some suffix2476 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2476
  | decide +kernel

theorem ok_root_7_3 : run_root_7 T4_3 suffix2476 = some suffix2476 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2476
  | decide +kernel

theorem ok_root_7_4 : run_root_7 T4_4 suffix2476 = some suffix2476 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2476
  | decide +kernel

theorem ok_root_7_5 : run_root_7 T4_5 suffix2476 = some suffix2476 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2476
  | decide +kernel

theorem ok_root_7_6 : run_root_7 T4_6 suffix2476 = some suffix2476 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2476
  | decide +kernel

theorem ok_root_7_7 : run_root_7 T4_7 suffix2476 = some suffix2478 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_7 ([1315058855493748482, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2478
  | decide +kernel

noncomputable def run_root_7_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_6.v).add T3_7.v).add T4_8.v).add v.v) T1_10 T2_6 T3_7 T4_8 v

theorem ok_root_7_8_0 : run_root_7_8 T5_0 suffix2478 = some suffix2508 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_0 ([0, 0, 3351360678964315802, 3054186810807509142, 3287634191099634962, 3643418295910507494, 4607338012443845198, 2404929136983484202, 2658578759508025350, 0, 3216290373448204294, 2540038349811385110, 3287634620323759218, 3643419102718632614, 4463074054846570702, 17, 2774224666660062674, 3463275263786280106, 2945362358771679798, 3670441206899081622, 17, 3008412070307177706, 3481289936876102622, 4607461749457208546, 0, 17, 17, 17, 2999404845441656282, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2508
  | decide +kernel

theorem ok_root_7_8_1 : run_root_7_8 T5_1 suffix2508 = some suffix2508 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2508
  | decide +kernel

theorem ok_root_7_8_2 : run_root_7_8 T5_2 suffix2508 = some suffix2508 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2508
  | decide +kernel

theorem ok_root_7_8_3 : run_root_7_8 T5_3 suffix2508 = some suffix2508 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2508
  | decide +kernel

theorem ok_root_7_8_4 : run_root_7_8 T5_4 suffix2508 = some suffix2508 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2508
  | decide +kernel

theorem ok_root_7_8_5 : run_root_7_8 T5_5 suffix2508 = some suffix2508 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2508
  | decide +kernel

theorem ok_root_7_8_6 : run_root_7_8 T5_6 suffix2508 = some suffix2508 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2508
  | decide +kernel

theorem ok_root_7_8_7 : run_root_7_8 T5_7 suffix2508 = some suffix2508 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2508
  | decide +kernel

theorem ok_root_7_8_8 : run_root_7_8 T5_8 suffix2508 = some suffix2508 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2508
  | decide +kernel

theorem ok_root_7_8_9 : run_root_7_8 T5_9 suffix2508 = some suffix2508 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2508
  | decide +kernel

theorem ok_root_7_8_10 : run_root_7_8 T5_10 suffix2508 = some suffix2511 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_10 ([0, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2511
  | decide +kernel

theorem ok_root_7_8_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_6.l T3_7.l T4_8.l T5_11.l suffix2512 = some suffix2513 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_6.l T3_7.l T4_8.l T5_11.l ([6195798441325946] ++ tail) = some tail from by
      intro tail
      rfl) suffix2513
  | decide +kernel

theorem ok_root_7_8_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_6.l T3_7.l T4_8.l T5_11.r suffix2513 = some suffix2513 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_6.l T3_7.l T4_8.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2513
  | decide +kernel

theorem ok_root_7_8_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_6.l T3_7.l T4_8.r T5_11.l suffix2513 = some suffix2522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_6.l T3_7.l T4_8.r T5_11.l ([0, 21, 21, 21, 13, 5162764967842694, 21, 6310491222500658, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2522
  | decide +kernel

theorem ok_root_7_8_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_6.l T3_7.l T4_8.r T5_11.r suffix2522 = some suffix2528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_6.l T3_7.l T4_8.r T5_11.r ([0, 6705929385067986, 671343795416371462, 6064828475605430, 1325680808645533702, 5906017437427290] ++ tail) = some tail from by
      intro tail
      rfl) suffix2528
  | decide +kernel

theorem ok_root_7_8_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_6.l T3_7.r T4_8.l T5_11.l suffix2528 = some suffix2528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_6.l T3_7.r T4_8.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2528
  | decide +kernel

theorem ok_root_7_8_11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_6.l T3_7.r T4_8.l T5_11.r suffix2528 = some suffix2528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_6.l T3_7.r T4_8.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2528
  | decide +kernel

theorem ok_root_7_8_11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_6.l T3_7.r T4_8.r T5_11.l suffix2528 = some suffix2528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_6.l T3_7.r T4_8.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2528
  | decide +kernel

theorem ok_root_7_8_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_6.l T3_7.r T4_8.r T5_11.r suffix2528 = some suffix2528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_6.l T3_7.r T4_8.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2528
  | decide +kernel

theorem ok_root_7_8_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_6.r T3_7.l T4_8.l T5_11.l suffix2528 = some suffix2529 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_6.r T3_7.l T4_8.l T5_11.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2529
  | decide +kernel

theorem ok_root_7_8_11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_6.r T3_7.l T4_8.l T5_11.r suffix2529 = some suffix2530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_6.r T3_7.l T4_8.l T5_11.r ([2702166900425213778] ++ tail) = some tail from by
      intro tail
      rfl) suffix2530
  | decide +kernel

theorem ok_root_7_8_11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_6.r T3_7.l T4_8.r T5_11.l suffix2530 = some suffix2541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_6.r T3_7.l T4_8.r T5_11.l ([0, 21, 21, 21, 5983631091890906, 472885734093305282, 21, 5764884179678994, 21, 4942066987440538, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2541
  | decide +kernel

theorem ok_root_7_8_11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_6.r T3_7.l T4_8.r T5_11.r suffix2541 = some suffix2732 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_6.r T3_7.l T4_8.r T5_11.r ([0, 473157696388183634, 0, 21, 21, 15026677522049306, 21, 21, 203680255551220290, 21, 21, 887849527689176722, 21, 231006168927881042, 21, 21, 490898960739047666, 1085514797508810658, 5363790978492954, 392541357809928378, 21, 21, 21, 0, 879308117637056722, 924666021709227482, 1122273979485382434, 1721367104904439226, 21, 17, 17, 0, 21, 1085373329876228594, 21, 473350102332631946, 21, 247703296339074582, 923243000127601846, 17, 1468179504059259034, 4615435978300370, 644073617829976642, 21, 40855683128404866, 17, 725085161363709038, 1315056502322141978, 21, 17, 0, 1171531146927385082, 13, 13, 1882510635526494082, 1405393018138060922, 2018049727587256058, 671473920039750186, 17, 13, 1882509909543049658, 2413934614209083474, 977287007488252706, 1495271316250257890, 21, 500372335751531250, 1423144984994198674, 2305850280130872174, 0, 725201212134331834, 1315357421143467114, 5496655925798562, 627028580553163946, 21, 725438749595010802, 21, 41525401673025482, 1157431842634667842, 1585273764452783602, 4686826983225426, 779393803804993098, 17, 17, 21, 131051551122319618, 1495202510514033566, 1945562499247174118, 220817067689112062, 1279584831808364678, 17, 1233993809745831162, 5065853542967066, 509495443288548698, 1783432327909094818, 2152727463178130522, 968281431035499922, 1603288918742381398, 17, 17, 130612003825948810, 644022327246227170, 0, 1819918917673009982, 1361277961635758894, 1955893849936699870, 663136465099409010, 2017619337421091994, 1558771548727878818, 2162447412841644862, 779719379505137554, 2396019262091083878, 2054617066075521030, 2550333867514781702, 1666453749002568654, 1158207226366641150, 1694302699200905918, 2522022649969988366, 2882310689038307758, 2260814473297170670, 2819656582473252870, 17, 1261182559097275730, 1810824015185724422, 5312023460775914, 518142088628717138, 17, 17, 0, 17, 1900525256963471170, 689057249116273106, 1297043044477433890, 17, 17, 21, 409834330529028650, 17, 17, 1279028198582975162, 1801445566618286442, 17, 17, 17, 17, 17, 1486194606000142250, 2008612034223683074, 17, 17, 707072120021473682, 1148424797822343242, 17, 1873503606682941698, 2314856207224764338, 17, 17, 17, 0, 2260813201508988466, 2603086799076226330, 1891518109650777698, 2477030050465006754, 17, 968333409475455170, 1531441692570863458, 17, 17, 2296841397006317578, 2765215715504289442, 17, 17, 1423143584994097570, 1864496314259081330, 2639115758918309098, 2936353360228643798, 2522022323309417546, 3035432689687769734, 17, 17, 1594281126765016818, 2035633907619906946, 17, 17, 2747201660026279514, 3161532791606727922, 17, 17, 1909532541966383138, 2287834885054912250, 121604761302768098, 1297043911992862858] ++ tail) = some tail from by
      intro tail
      rfl) suffix2732
  | decide +kernel

theorem ok_root_7_8_11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_6.r T3_7.r T4_8.l T5_11.l suffix2732 = some suffix2732 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_6.r T3_7.r T4_8.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2732
  | decide +kernel

theorem ok_root_7_8_11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_6.r T3_7.r T4_8.l T5_11.r suffix2732 = some suffix2732 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_6.r T3_7.r T4_8.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2732
  | decide +kernel

theorem ok_root_7_8_11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_6.r T3_7.r T4_8.r T5_11.l suffix2732 = some suffix2732 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_6.r T3_7.r T4_8.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2732
  | decide +kernel

theorem ok_root_7_8_11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_6.r T3_7.r T4_8.r T5_11.r suffix2732 = some suffix2733 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_6.r T3_7.r T4_8.r T5_11.r ([5602088070023434] ++ tail) = some tail from by
      intro tail
      rfl) suffix2733
  | decide +kernel

theorem ok_root_7_8_11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_8.l.v).add T5_11.l.v) T1_10.r T2_6.l T3_7.l T4_8.l T5_11.l suffix2733 = some suffix2734 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_8.l.v).add T5_11.l.v) T1_10.r T2_6.l T3_7.l T4_8.l T5_11.l ([373877933262860686] ++ tail) = some tail from by
      intro tail
      rfl) suffix2734
  | decide +kernel

theorem ok_root_7_8_11_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.r T2_6.l T3_7.l T4_8.l T5_11.r suffix2734 = some suffix2734 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.r T2_6.l T3_7.l T4_8.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2734
  | decide +kernel

theorem ok_root_7_8_11_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_8.r.v).add T5_11.l.v) T1_10.r T2_6.l T3_7.l T4_8.r T5_11.l suffix2734 = some suffix2735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_8.r.v).add T5_11.l.v) T1_10.r T2_6.l T3_7.l T4_8.r T5_11.l ([6196425397752486] ++ tail) = some tail from by
      intro tail
      rfl) suffix2735
  | decide +kernel

theorem ok_root_7_8_11_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_8.r.v).add T5_11.r.v) T1_10.r T2_6.l T3_7.l T4_8.r T5_11.r suffix2735 = some suffix2736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_8.r.v).add T5_11.r.v) T1_10.r T2_6.l T3_7.l T4_8.r T5_11.r ([816475343604944902] ++ tail) = some tail from by
      intro tail
      rfl) suffix2736
  | decide +kernel

theorem ok_root_7_8_11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.r.v).add T4_8.l.v).add T5_11.l.v) T1_10.r T2_6.l T3_7.r T4_8.l T5_11.l suffix2736 = some suffix2736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.r.v).add T4_8.l.v).add T5_11.l.v) T1_10.r T2_6.l T3_7.r T4_8.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2736
  | decide +kernel

theorem ok_root_7_8_11_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.r.v).add T4_8.l.v).add T5_11.r.v) T1_10.r T2_6.l T3_7.r T4_8.l T5_11.r suffix2736 = some suffix2736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.r.v).add T4_8.l.v).add T5_11.r.v) T1_10.r T2_6.l T3_7.r T4_8.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2736
  | decide +kernel

theorem ok_root_7_8_11_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.r.v).add T4_8.r.v).add T5_11.l.v) T1_10.r T2_6.l T3_7.r T4_8.r T5_11.l suffix2736 = some suffix2737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.r.v).add T4_8.r.v).add T5_11.l.v) T1_10.r T2_6.l T3_7.r T4_8.r T5_11.l ([5532165960885850] ++ tail) = some tail from by
      intro tail
      rfl) suffix2737
  | decide +kernel

theorem ok_root_7_8_11_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.r.v).add T4_8.r.v).add T5_11.r.v) T1_10.r T2_6.l T3_7.r T4_8.r T5_11.r suffix2737 = some suffix2738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.r.v).add T4_8.r.v).add T5_11.r.v) T1_10.r T2_6.l T3_7.r T4_8.r T5_11.r ([347216975110079858] ++ tail) = some tail from by
      intro tail
      rfl) suffix2738
  | decide +kernel

theorem ok_root_7_8_11_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.l.v).add T4_8.l.v).add T5_11.l.v) T1_10.r T2_6.r T3_7.l T4_8.l T5_11.l suffix2738 = some suffix2739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.l.v).add T4_8.l.v).add T5_11.l.v) T1_10.r T2_6.r T3_7.l T4_8.l T5_11.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2739
  | decide +kernel

theorem ok_root_7_8_11_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.r T2_6.r T3_7.l T4_8.l T5_11.r suffix2739 = some suffix2740 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.r T2_6.r T3_7.l T4_8.l T5_11.r ([2873303832143136490] ++ tail) = some tail from by
      intro tail
      rfl) suffix2740
  | decide +kernel

theorem ok_root_7_8_11_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.l.v).add T4_8.r.v).add T5_11.l.v) T1_10.r T2_6.r T3_7.l T4_8.r T5_11.l suffix2740 = some suffix2747 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.l.v).add T4_8.r.v).add T5_11.l.v) T1_10.r T2_6.r T3_7.l T4_8.r T5_11.l ([0, 17, 446058671734895622, 4538559637067554, 1206972609405482850, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2747
  | decide +kernel

theorem ok_root_7_8_11_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.l.v).add T4_8.r.v).add T5_11.r.v) T1_10.r T2_6.r T3_7.l T4_8.r T5_11.r suffix2747 = some suffix2827 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.l.v).add T4_8.r.v).add T5_11.r.v) T1_10.r T2_6.r T3_7.l T4_8.r T5_11.r ([0, 2134713906037461950, 2693160122534814390, 1351088614569111934, 2432172006841327622, 17, 17, 797145577110316506, 1648325760830145674, 17, 17, 0, 5, 17, 2233792349849179554, 2675145010570851338, 17, 17, 17, 1828468469993379474, 5, 2828266839253874186, 17, 17, 17, 5, 2900334096540496854, 3278627592172573238, 17, 17, 17, 5, 5, 17, 0, 17, 3260612713553138342, 3125504930651624022, 3562354111967228046, 17, 17, 2206770813132223810, 2585073207802282974, 17, 17, 3197561914477253818, 3553346250914493270, 17, 17, 17, 2702166248039609754, 17, 1, 3661433526449524862, 3805865331075084294, 17, 17, 2756210104770753462, 3080469303916581470, 5, 17, 3616396954373534510, 3931648902779564494, 17, 17, 17, 3089475996101162058, 17, 17, 1405130766155798506, 2080670512860325602, 2323866150694711406, 2873718266582114310, 1837476944521626818, 2368901657802679182, 2621102823713371274, 3125505806254027558, 17, 17, 2558052210465031650] ++ tail) = some tail from by
      intro tail
      rfl) suffix2827
  | decide +kernel

theorem ok_root_7_8_11_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.r.v).add T4_8.l.v).add T5_11.l.v) T1_10.r T2_6.r T3_7.r T4_8.l T5_11.l suffix2827 = some suffix2827 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.r.v).add T4_8.l.v).add T5_11.l.v) T1_10.r T2_6.r T3_7.r T4_8.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2827
  | decide +kernel

theorem ok_root_7_8_11_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.r.v).add T4_8.l.v).add T5_11.r.v) T1_10.r T2_6.r T3_7.r T4_8.l T5_11.r suffix2827 = some suffix2828 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.r.v).add T4_8.l.v).add T5_11.r.v) T1_10.r T2_6.r T3_7.r T4_8.l T5_11.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2828
  | decide +kernel

theorem ok_root_7_8_11_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.r.v).add T4_8.r.v).add T5_11.l.v) T1_10.r T2_6.r T3_7.r T4_8.r T5_11.l suffix2828 = some suffix2829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.r.v).add T4_8.r.v).add T5_11.l.v) T1_10.r T2_6.r T3_7.r T4_8.r T5_11.l ([220684730133313522] ++ tail) = some tail from by
      intro tail
      rfl) suffix2829
  | decide +kernel

theorem ok_root_7_8_11_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.r.v).add T4_8.r.v).add T5_11.r.v) T1_10.r T2_6.r T3_7.r T4_8.r T5_11.r suffix2829 = some suffix2840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.r.v).add T4_8.r.v).add T5_11.r.v) T1_10.r T2_6.r T3_7.r T4_8.r T5_11.r ([0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2840
  | decide +kernel

theorem ok_root_7_8_11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_6.v).add T3_7.v).add T4_8.v).add T5_11.v) T1_10 T2_6 T3_7 T4_8 T5_11 suffix2511 = some suffix2840 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_10 T2_6 T3_7 T4_8 T5_11 suffix2512 = some suffix2840
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2733)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2528)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2528)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2513)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2513)
            · exact ok_root_7_8_11_b0
            · exact ok_root_7_8_11_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2522)
            · exact ok_root_7_8_11_b2
            · exact ok_root_7_8_11_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2528)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2528)
            · exact ok_root_7_8_11_b4
            · exact ok_root_7_8_11_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2528)
            · exact ok_root_7_8_11_b6
            · exact ok_root_7_8_11_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2732)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2530)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2529)
            · exact ok_root_7_8_11_b8
            · exact ok_root_7_8_11_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2541)
            · exact ok_root_7_8_11_b10
            · exact ok_root_7_8_11_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2732)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2732)
            · exact ok_root_7_8_11_b12
            · exact ok_root_7_8_11_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2732)
            · exact ok_root_7_8_11_b14
            · exact ok_root_7_8_11_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2738)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2736)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2734)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2734)
            · exact ok_root_7_8_11_b16
            · exact ok_root_7_8_11_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2735)
            · exact ok_root_7_8_11_b18
            · exact ok_root_7_8_11_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2736)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2736)
            · exact ok_root_7_8_11_b20
            · exact ok_root_7_8_11_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2737)
            · exact ok_root_7_8_11_b22
            · exact ok_root_7_8_11_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2827)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2740)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2739)
            · exact ok_root_7_8_11_b24
            · exact ok_root_7_8_11_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2747)
            · exact ok_root_7_8_11_b26
            · exact ok_root_7_8_11_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2828)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2827)
            · exact ok_root_7_8_11_b28
            · exact ok_root_7_8_11_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2829)
            · exact ok_root_7_8_11_b30
            · exact ok_root_7_8_11_b31

theorem ok_root_7_8 : run_root_7 T4_8 suffix2478 = some suffix2840 := by
  have h12 : allH [] run_root_7_8 suffix2840 = some suffix2840 := rfl
  have h11 := prepend (f := run_root_7_8) ok_root_7_8_11 h12
  have h10 := prepend (f := run_root_7_8) ok_root_7_8_10 h11
  have h9 := prepend (f := run_root_7_8) ok_root_7_8_9 h10
  have h8 := prepend (f := run_root_7_8) ok_root_7_8_8 h9
  have h7 := prepend (f := run_root_7_8) ok_root_7_8_7 h8
  have h6 := prepend (f := run_root_7_8) ok_root_7_8_6 h7
  have h5 := prepend (f := run_root_7_8) ok_root_7_8_5 h6
  have h4 := prepend (f := run_root_7_8) ok_root_7_8_4 h5
  have h3 := prepend (f := run_root_7_8) ok_root_7_8_3 h4
  have h2 := prepend (f := run_root_7_8) ok_root_7_8_2 h3
  have h1 := prepend (f := run_root_7_8) ok_root_7_8_1 h2
  have h0 := prepend (f := run_root_7_8) ok_root_7_8_0 h1
  exact h0

noncomputable def run_root_7_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_6.v).add T3_7.v).add T4_9.v).add v.v) T1_10 T2_6 T3_7 T4_9 v

theorem ok_root_7_9_0_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_9.l.v).add T5_0.l.v) T1_10.l T2_6.l T3_7.l T4_9.l T5_0.l suffix2841 = some suffix2842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_9.l.v).add T5_0.l.v) T1_10.l T2_6.l T3_7.l T4_9.l T5_0.l ([2714072756118361458] ++ tail) = some tail from by
      intro tail
      rfl) suffix2842
  | decide +kernel

theorem ok_root_7_9_0_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_9.l.v).add T5_0.r.v) T1_10.l T2_6.l T3_7.l T4_9.l T5_0.r suffix2842 = some suffix2842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_9.l.v).add T5_0.r.v) T1_10.l T2_6.l T3_7.l T4_9.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2842
  | decide +kernel

theorem ok_root_7_9_0_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_9.r.v).add T5_0.l.v) T1_10.l T2_6.l T3_7.l T4_9.r T5_0.l suffix2842 = some suffix2842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_9.r.v).add T5_0.l.v) T1_10.l T2_6.l T3_7.l T4_9.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2842
  | decide +kernel

theorem ok_root_7_9_0_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_9.r.v).add T5_0.r.v) T1_10.l T2_6.l T3_7.l T4_9.r T5_0.r suffix2842 = some suffix2842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_9.r.v).add T5_0.r.v) T1_10.l T2_6.l T3_7.l T4_9.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2842
  | decide +kernel

theorem ok_root_7_9_0_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_9.l.v).add T5_0.l.v) T1_10.l T2_6.l T3_7.r T4_9.l T5_0.l suffix2842 = some suffix2842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_9.l.v).add T5_0.l.v) T1_10.l T2_6.l T3_7.r T4_9.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2842
  | decide +kernel

theorem ok_root_7_9_0_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_9.l.v).add T5_0.r.v) T1_10.l T2_6.l T3_7.r T4_9.l T5_0.r suffix2842 = some suffix2842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_9.l.v).add T5_0.r.v) T1_10.l T2_6.l T3_7.r T4_9.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2842
  | decide +kernel

theorem ok_root_7_9_0_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_9.r.v).add T5_0.l.v) T1_10.l T2_6.l T3_7.r T4_9.r T5_0.l suffix2842 = some suffix2842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_9.r.v).add T5_0.l.v) T1_10.l T2_6.l T3_7.r T4_9.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2842
  | decide +kernel

theorem ok_root_7_9_0_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_9.r.v).add T5_0.r.v) T1_10.l T2_6.l T3_7.r T4_9.r T5_0.r suffix2842 = some suffix2842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_9.r.v).add T5_0.r.v) T1_10.l T2_6.l T3_7.r T4_9.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2842
  | decide +kernel

theorem ok_root_7_9_0_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_9.l.v).add T5_0.l.v) T1_10.l T2_6.r T3_7.l T4_9.l T5_0.l suffix2842 = some suffix2968 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_9.l.v).add T5_0.l.v) T1_10.l T2_6.r T3_7.l T4_9.l T5_0.l ([0, 2551810584601433634, 0, 2091255332022044770, 2065439176261638562, 13, 2695598157244407102, 3308079545835330042, 1182020625292770798, 2483574025843852938, 2955902883738842274, 2623814620841793342, 2831069039923566170, 1150910123720317498, 2631, 3482193895425295922, 2631, 3790017645663754178, 1667173525390944802, 1190948900228529422, 2091765711448840826, 4483272723648222914, 0, 2552473855054584802, 5, 2291327731557734642, 2631, 3119936521914816794, 2616035100906756818, 1624473629016202286, 5, 5, 1587098584619367478, 1993531192346942450, 3037804641367625990, 2750391866519197314, 1550957512742671978, 5, 0, 2655, 3518677207357702518, 2631, 3290533285238674358, 1649450514642192114, 1362570853660760186, 2101178664317097698, 2631, 4157408551593116438, 2631, 4609717071541089298, 2655, 2567735430428198602, 2631, 2469971615182493802, 2651, 3806978149176647686, 2651, 3997669198942826502, 2655, 2766194066605712046, 2655, 2578525414041326658, 2651, 4607768951897112686, 2631, 2631, 2651, 3143800590474167330, 2651, 2655, 4608969704332637174, 0, 2534715882895054722, 5, 5, 1687630349867161946, 2631, 3466925039645890426, 2805432798788196858, 5, 2631, 2354056966076111226, 1985320545285053210, 2985313683338433890, 3273315223968158826, 2733314336616355674, 5, 1966963739659868138, 5, 5, 2631, 4079705168789116162, 3148014516659304626, 3390909718212908898, 2655, 2655, 2201687064406137410, 5, 3835512055343880002, 0, 357978136605891274, 1068028353557891642, 339444051516824782, 1163717158304365258, 1225822333866288994, 628036179702323458, 1506360994400573258, 6372210910698210, 1414418677161339050, 1964033822280124202, 2655, 1523776756493007066, 707556120681376314, 5923064731425870, 618509427020266202, 3554521260442523458, 0, 854121208361262222, 5, 1192006074882857394, 1052332634560011178, 1732305655005452746, 1462709869810293602, 196349857747705078, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2968
  | decide +kernel

theorem ok_root_7_9_0_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_9.l.v).add T5_0.r.v) T1_10.l T2_6.r T3_7.l T4_9.l T5_0.r suffix2968 = some suffix2969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_9.l.v).add T5_0.r.v) T1_10.l T2_6.r T3_7.l T4_9.l T5_0.r ([4231371022558828242] ++ tail) = some tail from by
      intro tail
      rfl) suffix2969
  | decide +kernel

theorem ok_root_7_9_0_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_9.r.v).add T5_0.l.v) T1_10.l T2_6.r T3_7.l T4_9.r T5_0.l suffix2969 = some suffix2973 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_9.r.v).add T5_0.l.v) T1_10.l T2_6.r T3_7.l T4_9.r T5_0.l ([0, 5, 3020910758557915746, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2973
  | decide +kernel

theorem ok_root_7_9_0_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_9.r.v).add T5_0.r.v) T1_10.l T2_6.r T3_7.l T4_9.r T5_0.r suffix2973 = some suffix2973 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_9.r.v).add T5_0.r.v) T1_10.l T2_6.r T3_7.l T4_9.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2973
  | decide +kernel

theorem ok_root_7_9_0_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_9.l.v).add T5_0.l.v) T1_10.l T2_6.r T3_7.r T4_9.l T5_0.l suffix2973 = some suffix2974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_9.l.v).add T5_0.l.v) T1_10.l T2_6.r T3_7.r T4_9.l T5_0.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2974
  | decide +kernel

theorem ok_root_7_9_0_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_9.l.v).add T5_0.r.v) T1_10.l T2_6.r T3_7.r T4_9.l T5_0.r suffix2974 = some suffix2974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_9.l.v).add T5_0.r.v) T1_10.l T2_6.r T3_7.r T4_9.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2974
  | decide +kernel

theorem ok_root_7_9_0_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_9.r.v).add T5_0.l.v) T1_10.l T2_6.r T3_7.r T4_9.r T5_0.l suffix2974 = some suffix2974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_9.r.v).add T5_0.l.v) T1_10.l T2_6.r T3_7.r T4_9.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2974
  | decide +kernel

theorem ok_root_7_9_0_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_9.r.v).add T5_0.r.v) T1_10.l T2_6.r T3_7.r T4_9.r T5_0.r suffix2974 = some suffix2974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_9.r.v).add T5_0.r.v) T1_10.l T2_6.r T3_7.r T4_9.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2974
  | decide +kernel

theorem ok_root_7_9_0_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_9.l.v).add T5_0.l.v) T1_10.r T2_6.l T3_7.l T4_9.l T5_0.l suffix2974 = some suffix2975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_9.l.v).add T5_0.l.v) T1_10.r T2_6.l T3_7.l T4_9.l T5_0.l ([3218037411191771142] ++ tail) = some tail from by
      intro tail
      rfl) suffix2975
  | decide +kernel

theorem ok_root_7_9_0_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_9.l.v).add T5_0.r.v) T1_10.r T2_6.l T3_7.l T4_9.l T5_0.r suffix2975 = some suffix2975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_9.l.v).add T5_0.r.v) T1_10.r T2_6.l T3_7.l T4_9.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2975
  | decide +kernel

theorem ok_root_7_9_0_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_9.r.v).add T5_0.l.v) T1_10.r T2_6.l T3_7.l T4_9.r T5_0.l suffix2975 = some suffix2975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_9.r.v).add T5_0.l.v) T1_10.r T2_6.l T3_7.l T4_9.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2975
  | decide +kernel

theorem ok_root_7_9_0_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_9.r.v).add T5_0.r.v) T1_10.r T2_6.l T3_7.l T4_9.r T5_0.r suffix2975 = some suffix2975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_9.r.v).add T5_0.r.v) T1_10.r T2_6.l T3_7.l T4_9.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2975
  | decide +kernel

theorem ok_root_7_9_0_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.r.v).add T4_9.l.v).add T5_0.l.v) T1_10.r T2_6.l T3_7.r T4_9.l T5_0.l suffix2975 = some suffix2975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.r.v).add T4_9.l.v).add T5_0.l.v) T1_10.r T2_6.l T3_7.r T4_9.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2975
  | decide +kernel


end MUB6Joint.Seed0Native.Slab10_06
