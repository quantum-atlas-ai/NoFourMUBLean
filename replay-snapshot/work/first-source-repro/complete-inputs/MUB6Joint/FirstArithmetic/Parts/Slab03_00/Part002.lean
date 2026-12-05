import MUB6Joint.FirstArithmetic.Parts.Slab03_00.Part001

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab03_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_4_6_2_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_4.l.v).add T4_6.r.v).add T5_2.l.v) T1_3.r T2_0.r T3_4.l T4_6.r T5_2.l suffix1552 = some suffix1552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_4.l.v).add T4_6.r.v).add T5_2.l.v) T1_3.r T2_0.r T3_4.l T4_6.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1552
  | decide +kernel

theorem ok_root_4_6_2_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_4.l.v).add T4_6.r.v).add T5_2.r.v) T1_3.r T2_0.r T3_4.l T4_6.r T5_2.r suffix1552 = some suffix1552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_4.l.v).add T4_6.r.v).add T5_2.r.v) T1_3.r T2_0.r T3_4.l T4_6.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1552
  | decide +kernel

theorem ok_root_4_6_2_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_4.r.v).add T4_6.l.v).add T5_2.l.v) T1_3.r T2_0.r T3_4.r T4_6.l T5_2.l suffix1552 = some suffix1563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_4.r.v).add T4_6.l.v).add T5_2.l.v) T1_3.r T2_0.r T3_4.r T4_6.l T5_2.l ([0, 21, 21, 4609454201720935406, 3709420714630059410, 21, 21, 21, 4293498961429272018, 21, 3960708225937970506] ++ tail) = some tail from by
      intro tail
      rfl) suffix1563
  | decide +kernel

theorem ok_root_4_6_2_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_4.r.v).add T4_6.l.v).add T5_2.r.v) T1_3.r T2_0.r T3_4.r T4_6.l T5_2.r suffix1563 = some suffix1564 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_4.r.v).add T4_6.l.v).add T5_2.r.v) T1_3.r T2_0.r T3_4.r T4_6.l T5_2.r ([4015356938714880146] ++ tail) = some tail from by
      intro tail
      rfl) suffix1564
  | decide +kernel

theorem ok_root_4_6_2_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_4.r.v).add T4_6.r.v).add T5_2.l.v) T1_3.r T2_0.r T3_4.r T4_6.r T5_2.l suffix1564 = some suffix1565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_4.r.v).add T4_6.r.v).add T5_2.l.v) T1_3.r T2_0.r T3_4.r T4_6.r T5_2.l ([4608574986985723394] ++ tail) = some tail from by
      intro tail
      rfl) suffix1565
  | decide +kernel

theorem ok_root_4_6_2_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_4.r.v).add T4_6.r.v).add T5_2.r.v) T1_3.r T2_0.r T3_4.r T4_6.r T5_2.r suffix1565 = some suffix1565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_4.r.v).add T4_6.r.v).add T5_2.r.v) T1_3.r T2_0.r T3_4.r T4_6.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1565
  | decide +kernel

theorem ok_root_4_6_2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_3.v).add T2_0.v).add T3_4.v).add T4_6.v).add T5_2.v) T1_3 T2_0 T3_4 T4_6 T5_2 suffix1213 = some suffix1565 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_3 T2_0 T3_4 T4_6 T5_2 suffix1214 = some suffix1565
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1547)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1271)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1215)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1215)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1215)
            · exact ok_root_4_6_2_b0
            · exact ok_root_4_6_2_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1215)
            · exact ok_root_4_6_2_b2
            · exact ok_root_4_6_2_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1271)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1270)
            · exact ok_root_4_6_2_b4
            · exact ok_root_4_6_2_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1271)
            · exact ok_root_4_6_2_b6
            · exact ok_root_4_6_2_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1272)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1272)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1272)
            · exact ok_root_4_6_2_b8
            · exact ok_root_4_6_2_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1272)
            · exact ok_root_4_6_2_b10
            · exact ok_root_4_6_2_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1539)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1538)
            · exact ok_root_4_6_2_b12
            · exact ok_root_4_6_2_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1546)
            · exact ok_root_4_6_2_b14
            · exact ok_root_4_6_2_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1551)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1547)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1547)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1547)
            · exact ok_root_4_6_2_b16
            · exact ok_root_4_6_2_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1547)
            · exact ok_root_4_6_2_b18
            · exact ok_root_4_6_2_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1551)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1551)
            · exact ok_root_4_6_2_b20
            · exact ok_root_4_6_2_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1551)
            · exact ok_root_4_6_2_b22
            · exact ok_root_4_6_2_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1552)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1552)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1552)
            · exact ok_root_4_6_2_b24
            · exact ok_root_4_6_2_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1552)
            · exact ok_root_4_6_2_b26
            · exact ok_root_4_6_2_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1564)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1563)
            · exact ok_root_4_6_2_b28
            · exact ok_root_4_6_2_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1565)
            · exact ok_root_4_6_2_b30
            · exact ok_root_4_6_2_b31

theorem ok_root_4_6_3 : run_root_4_6 T5_3 suffix1565 = some suffix1566 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1566
  | decide +kernel

theorem ok_root_4_6_4 : run_root_4_6 T5_4 suffix1566 = some suffix1566 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1566
  | decide +kernel

theorem ok_root_4_6_5 : run_root_4_6 T5_5 suffix1566 = some suffix1566 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1566
  | decide +kernel

theorem ok_root_4_6_6 : run_root_4_6 T5_6 suffix1566 = some suffix1566 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1566
  | decide +kernel

theorem ok_root_4_6_7 : run_root_4_6 T5_7 suffix1566 = some suffix1566 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1566
  | decide +kernel

theorem ok_root_4_6_8 : run_root_4_6 T5_8 suffix1566 = some suffix1566 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1566
  | decide +kernel

theorem ok_root_4_6_9 : run_root_4_6 T5_9 suffix1566 = some suffix1566 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1566
  | decide +kernel

theorem ok_root_4_6_10 : run_root_4_6 T5_10 suffix1566 = some suffix1566 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1566
  | decide +kernel

theorem ok_root_4_6_11 : run_root_4_6 T5_11 suffix1566 = some suffix1566 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1566
  | decide +kernel

theorem ok_root_4_6 : run_root_4 T4_6 suffix1045 = some suffix1566 := by
  have h12 : allH [] run_root_4_6 suffix1566 = some suffix1566 := rfl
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

theorem ok_root_4_7 : run_root_4 T4_7 suffix1566 = some suffix1568 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_7 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1568
  | decide +kernel

theorem ok_root_4_8 : run_root_4 T4_8 suffix1568 = some suffix1568 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1568
  | decide +kernel

theorem ok_root_4_9 : run_root_4 T4_9 suffix1568 = some suffix1568 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1568
  | decide +kernel

theorem ok_root_4_10 : run_root_4 T4_10 suffix1568 = some suffix1568 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1568
  | decide +kernel

theorem ok_root_4_11 : run_root_4 T4_11 suffix1568 = some suffix1568 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1568
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix337 = some suffix1568 := by
  have h12 : allH [] run_root_4 suffix1568 = some suffix1568 := rfl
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

noncomputable def run_root_5 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_3.v).add T2_0.v).add T3_5.v).add v.v) T1_3 T2_0 T3_5 v L5

theorem ok_root_5_0 : run_root_5 T4_0 suffix1568 = some suffix1568 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1568
  | decide +kernel

theorem ok_root_5_1 : run_root_5 T4_1 suffix1568 = some suffix1568 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1568
  | decide +kernel

theorem ok_root_5_2 : run_root_5 T4_2 suffix1568 = some suffix1568 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1568
  | decide +kernel

theorem ok_root_5_3 : run_root_5 T4_3 suffix1568 = some suffix1568 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1568
  | decide +kernel

theorem ok_root_5_4 : run_root_5 T4_4 suffix1568 = some suffix1569 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_4 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1569
  | decide +kernel

noncomputable def run_root_5_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_3.v).add T2_0.v).add T3_5.v).add T4_5.v).add v.v) T1_3 T2_0 T3_5 T4_5 v

theorem ok_root_5_5_0 : run_root_5_5 T5_0 suffix1569 = some suffix1569 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1569
  | decide +kernel

theorem ok_root_5_5_1 : run_root_5_5 T5_1 suffix1569 = some suffix1603 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_1 ([0, 0, 13, 13, 13, 0, 13, 13, 13, 13, 13, 13, 13, 13, 3880721899086799946, 13, 3817143738982221266, 13, 0, 13, 13, 13, 13, 13, 13, 3807424056624555850, 13, 3923229020172192074, 4195815543931061834, 0, 4385771734600663046, 4546868553324961798, 0, 4608907694266241534] ++ tail) = some tail from by
      intro tail
      rfl) suffix1603
  | decide +kernel

theorem ok_root_5_5_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.l.v) T1_3.l T2_0.l T3_5.l T4_5.l T5_2.l suffix1604 = some suffix1619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.l.v) T1_3.l T2_0.l T3_5.l T4_5.l T5_2.l ([0, 13, 17, 13, 17, 13, 13, 13, 13, 13, 17, 13, 17, 13, 1914026034975062458] ++ tail) = some tail from by
      intro tail
      rfl) suffix1619
  | decide +kernel

theorem ok_root_5_5_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.r.v) T1_3.l T2_0.l T3_5.l T4_5.l T5_2.r suffix1619 = some suffix1620 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.r.v) T1_3.l T2_0.l T3_5.l T4_5.l T5_2.r ([2148213034773871042] ++ tail) = some tail from by
      intro tail
      rfl) suffix1620
  | decide +kernel

theorem ok_root_5_5_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_5.l.v).add T4_5.r.v).add T5_2.l.v) T1_3.l T2_0.l T3_5.l T4_5.r T5_2.l suffix1620 = some suffix1795 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_5.l.v).add T4_5.r.v).add T5_2.l.v) T1_3.l T2_0.l T3_5.l T4_5.r T5_2.l ([0, 13, 17, 3182751916927576250, 17, 13, 17, 13, 17, 13, 2327644132037659394, 0, 13, 13, 13, 3182461645132864002, 13, 13, 13, 13, 13, 13, 13, 2849072127660907250, 13, 13, 13, 13, 13, 13, 13, 3646754619183261714, 13, 13, 13, 13, 13, 13, 13, 3245793515223640410, 13, 13, 13, 3237784673608606586, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 2777951316820650978, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 13, 1895360140746738226, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 17, 13, 13, 13, 13, 13, 13, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3273338481679304426, 17, 3764468335322817682, 17, 13, 17, 3467406682137846382, 17, 2921978546242504738, 2517508307397949554, 0, 13, 17, 4610129133126484862, 4611347812282639174, 13, 17, 13, 4494174619488117182, 13, 2859763779859794074, 4285491711346173122, 4611672993370153942, 13, 13, 13, 3926571533579060006, 4475510423924580358, 17, 21, 17, 13, 17, 1, 17, 4160069507169447966, 2886163282253583434, 4447614439571939334, 4151692695720488966, 13, 2841672137733837158, 4006208573299122182, 3683010007656181766, 3148012443780748914, 13, 1995090819628148498, 3111340836942636038, 2544530283086406794] ++ tail) = some tail from by
      intro tail
      rfl) suffix1795
  | decide +kernel

theorem ok_root_5_5_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_5.l.v).add T4_5.r.v).add T5_2.r.v) T1_3.l T2_0.l T3_5.l T4_5.r T5_2.r suffix1795 = some suffix1805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_5.l.v).add T4_5.r.v).add T5_2.r.v) T1_3.l T2_0.l T3_5.l T4_5.r T5_2.r ([0, 17, 17, 17, 17, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1805
  | decide +kernel

theorem ok_root_5_5_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_5.r.v).add T4_5.l.v).add T5_2.l.v) T1_3.l T2_0.l T3_5.r T4_5.l T5_2.l suffix1805 = some suffix1806 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_5.r.v).add T4_5.l.v).add T5_2.l.v) T1_3.l T2_0.l T3_5.r T4_5.l T5_2.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1806
  | decide +kernel

theorem ok_root_5_5_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_5.r.v).add T4_5.l.v).add T5_2.r.v) T1_3.l T2_0.l T3_5.r T4_5.l T5_2.r suffix1806 = some suffix1807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_5.r.v).add T4_5.l.v).add T5_2.r.v) T1_3.l T2_0.l T3_5.r T4_5.l T5_2.r ([1328558177806313666] ++ tail) = some tail from by
      intro tail
      rfl) suffix1807
  | decide +kernel

theorem ok_root_5_5_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_5.r.v).add T4_5.r.v).add T5_2.l.v) T1_3.l T2_0.l T3_5.r T4_5.r T5_2.l suffix1807 = some suffix1813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_5.r.v).add T4_5.r.v).add T5_2.l.v) T1_3.l T2_0.l T3_5.r T4_5.r T5_2.l ([0, 17, 13, 1796747141883651818, 17, 2094170535433634478] ++ tail) = some tail from by
      intro tail
      rfl) suffix1813
  | decide +kernel

theorem ok_root_5_5_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_5.r.v).add T4_5.r.v).add T5_2.r.v) T1_3.l T2_0.l T3_5.r T4_5.r T5_2.r suffix1813 = some suffix1816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_5.r.v).add T4_5.r.v).add T5_2.r.v) T1_3.l T2_0.l T3_5.r T4_5.r T5_2.r ([0, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1816
  | decide +kernel

theorem ok_root_5_5_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_5.l.v).add T4_5.l.v).add T5_2.l.v) T1_3.l T2_0.r T3_5.l T4_5.l T5_2.l suffix1816 = some suffix1817 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_5.l.v).add T4_5.l.v).add T5_2.l.v) T1_3.l T2_0.r T3_5.l T4_5.l T5_2.l ([1715304117361445570] ++ tail) = some tail from by
      intro tail
      rfl) suffix1817
  | decide +kernel

theorem ok_root_5_5_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_5.l.v).add T4_5.l.v).add T5_2.r.v) T1_3.l T2_0.r T3_5.l T4_5.l T5_2.r suffix1817 = some suffix1817 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_5.l.v).add T4_5.l.v).add T5_2.r.v) T1_3.l T2_0.r T3_5.l T4_5.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1817
  | decide +kernel

theorem ok_root_5_5_2_b10_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_5.l.l.v).add T4_5.r.l.v).add T5_2.l.l.v) T1_3.l.l T2_0.r.l T3_5.l.l T4_5.r.l T5_2.l.l suffix1818 = some suffix1819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_5.l.l.v).add T4_5.r.l.v).add T5_2.l.l.v) T1_3.l.l T2_0.r.l T3_5.l.l T4_5.r.l T5_2.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1819
  | decide +kernel

theorem ok_root_5_5_2_b10_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_5.l.l.v).add T4_5.r.l.v).add T5_2.l.r.v) T1_3.l.l T2_0.r.l T3_5.l.l T4_5.r.l T5_2.l.r suffix1819 = some suffix1820 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_5.l.l.v).add T4_5.r.l.v).add T5_2.l.r.v) T1_3.l.l T2_0.r.l T3_5.l.l T4_5.r.l T5_2.l.r ([1445202488282811598] ++ tail) = some tail from by
      intro tail
      rfl) suffix1820
  | decide +kernel

theorem ok_root_5_5_2_b10_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_5.l.l.v).add T4_5.r.r.v).add T5_2.l.l.v) T1_3.l.l T2_0.r.l T3_5.l.l T4_5.r.r T5_2.l.l suffix1820 = some suffix1853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_5.l.l.v).add T4_5.r.r.v).add T5_2.l.l.v) T1_3.l.l T2_0.r.l T3_5.l.l T4_5.r.r T5_2.l.l ([0, 13, 13, 13, 715, 13, 13, 13, 723, 13, 13, 13, 715, 13, 13, 13, 723, 13, 13, 13, 715, 13, 13, 13, 715, 13, 13, 13, 715, 13, 13, 13, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix1853
  | decide +kernel

theorem ok_root_5_5_2_b10_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_5.l.l.v).add T4_5.r.r.v).add T5_2.l.r.v) T1_3.l.l T2_0.r.l T3_5.l.l T4_5.r.r T5_2.l.r suffix1853 = some suffix1886 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_5.l.l.v).add T4_5.r.r.v).add T5_2.l.r.v) T1_3.l.l T2_0.r.l T3_5.l.l T4_5.r.r T5_2.l.r ([0, 1372775457541697222, 17, 2138440170102877622, 17, 13, 17, 723, 17, 683610640734007294, 225124114288820222, 1327748291577974782, 1026817821391175366, 395212864231010246, 8669638499430230, 1133737231927348902, 513407069103492838, 1166428409951292974, 17, 715, 17, 783498798534716886, 17, 723, 17, 216002201616220158, 522353916281625918, 715, 1301503262880439226, 8484474708086526, 9004839707401574, 723, 864688991700876162] ++ tail) = some tail from by
      intro tail
      rfl) suffix1886
  | decide +kernel

theorem ok_root_5_5_2_b10_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_5.l.r.v).add T4_5.r.l.v).add T5_2.l.l.v) T1_3.l.l T2_0.r.l T3_5.l.r T4_5.r.l T5_2.l.l suffix1886 = some suffix1887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_5.l.r.v).add T4_5.r.l.v).add T5_2.l.l.v) T1_3.l.l T2_0.r.l T3_5.l.r T4_5.r.l T5_2.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1887
  | decide +kernel

theorem ok_root_5_5_2_b10_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_5.l.r.v).add T4_5.r.l.v).add T5_2.l.r.v) T1_3.l.l T2_0.r.l T3_5.l.r T4_5.r.l T5_2.l.r suffix1887 = some suffix1888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_5.l.r.v).add T4_5.r.l.v).add T5_2.l.r.v) T1_3.l.l T2_0.r.l T3_5.l.r T4_5.r.l T5_2.l.r ([711238894684875762] ++ tail) = some tail from by
      intro tail
      rfl) suffix1888
  | decide +kernel

theorem ok_root_5_5_2_b10_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_5.l.r.v).add T4_5.r.r.v).add T5_2.l.l.v) T1_3.l.l T2_0.r.l T3_5.l.r T4_5.r.r T5_2.l.l suffix1888 = some suffix1917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_5.l.r.v).add T4_5.r.r.v).add T5_2.l.l.v) T1_3.l.l T2_0.r.l T3_5.l.r T4_5.r.r T5_2.l.l ([0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1917
  | decide +kernel

theorem ok_root_5_5_2_b10_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_5.l.r.v).add T4_5.r.r.v).add T5_2.l.r.v) T1_3.l.l T2_0.r.l T3_5.l.r T4_5.r.r T5_2.l.r suffix1917 = some suffix1950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_5.l.r.v).add T4_5.r.r.v).add T5_2.l.r.v) T1_3.l.l T2_0.r.l T3_5.l.r T4_5.r.r T5_2.l.r ([0, 13, 17, 1750572051094125490, 17, 13, 17, 13, 17, 13, 8326488061242934, 998391748930506110, 8950743857794734, 13, 17, 872159018220690566, 8537267759328542, 13, 17, 723, 17, 13, 17, 13, 17, 13, 8626350219787366, 723, 432343092860574474, 13, 17, 332435149208259386, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1950
  | decide +kernel

theorem ok_root_5_5_2_b10_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_5.l.l.v).add T4_5.r.l.v).add T5_2.l.l.v) T1_3.l.l T2_0.r.r T3_5.l.l T4_5.r.l T5_2.l.l suffix1950 = some suffix1951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_5.l.l.v).add T4_5.r.l.v).add T5_2.l.l.v) T1_3.l.l T2_0.r.r T3_5.l.l T4_5.r.l T5_2.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1951
  | decide +kernel

theorem ok_root_5_5_2_b10_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_5.l.l.v).add T4_5.r.l.v).add T5_2.l.r.v) T1_3.l.l T2_0.r.r T3_5.l.l T4_5.r.l T5_2.l.r suffix1951 = some suffix1951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_5.l.l.v).add T4_5.r.l.v).add T5_2.l.r.v) T1_3.l.l T2_0.r.r T3_5.l.l T4_5.r.l T5_2.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1951
  | decide +kernel

theorem ok_root_5_5_2_b10_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_5.l.l.v).add T4_5.r.r.v).add T5_2.l.l.v) T1_3.l.l T2_0.r.r T3_5.l.l T4_5.r.r T5_2.l.l suffix1951 = some suffix1976 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_5.l.l.v).add T4_5.r.r.v).add T5_2.l.l.v) T1_3.l.l T2_0.r.r T3_5.l.l T4_5.r.r T5_2.l.l ([0, 13, 13, 13, 1470486857634270966, 13, 13, 13, 1317232529118338590, 13, 1078436376332480510, 13, 826120267795165094, 13, 13, 13, 1191466026107883518, 13, 13, 13, 1015614500195667526, 13, 871315333109370878, 13, 393774962233618430] ++ tail) = some tail from by
      intro tail
      rfl) suffix1976
  | decide +kernel

theorem ok_root_5_5_2_b10_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_5.l.l.v).add T4_5.r.r.v).add T5_2.l.r.v) T1_3.l.l T2_0.r.r T3_5.l.l T4_5.r.r T5_2.l.r suffix1976 = some suffix1997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_5.l.l.v).add T4_5.r.r.v).add T5_2.l.r.v) T1_3.l.l T2_0.r.r T3_5.l.l T4_5.r.r T5_2.l.r ([0, 350058868150906878, 872449933148229630, 369072674754347006, 25667487557398526, 8142341446897302, 466976072670703614, 8555714483179398, 619914506651881470, 241471108683935742, 8028267140370182, 8212702145552270, 476842115461070846, 999208123493260302, 7882625432874590, 8371804754574638, 8212199798333270, 260907875688258758, 305059289662234558, 7592629517459198, 116309057450548526] ++ tail) = some tail from by
      intro tail
      rfl) suffix1997
  | decide +kernel

theorem ok_root_5_5_2_b10_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_5.l.r.v).add T4_5.r.l.v).add T5_2.l.l.v) T1_3.l.l T2_0.r.r T3_5.l.r T4_5.r.l T5_2.l.l suffix1997 = some suffix1997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_5.l.r.v).add T4_5.r.l.v).add T5_2.l.l.v) T1_3.l.l T2_0.r.r T3_5.l.r T4_5.r.l T5_2.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1997
  | decide +kernel

theorem ok_root_5_5_2_b10_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_5.l.r.v).add T4_5.r.l.v).add T5_2.l.r.v) T1_3.l.l T2_0.r.r T3_5.l.r T4_5.r.l T5_2.l.r suffix1997 = some suffix1997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_5.l.r.v).add T4_5.r.l.v).add T5_2.l.r.v) T1_3.l.l T2_0.r.r T3_5.l.r T4_5.r.l T5_2.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1997
  | decide +kernel

theorem ok_root_5_5_2_b10_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_5.l.r.v).add T4_5.r.r.v).add T5_2.l.l.v) T1_3.l.l T2_0.r.r T3_5.l.r T4_5.r.r T5_2.l.l suffix1997 = some suffix2012 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_5.l.r.v).add T4_5.r.r.v).add T5_2.l.l.v) T1_3.l.l T2_0.r.r T3_5.l.r T4_5.r.r T5_2.l.l ([0, 13, 13, 13, 13, 13, 13, 13, 699993090050637518, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2012
  | decide +kernel

theorem ok_root_5_5_2_b10_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_5.l.r.v).add T4_5.r.r.v).add T5_2.l.r.v) T1_3.l.l T2_0.r.r T3_5.l.r T4_5.r.r T5_2.l.r suffix2012 = some suffix2037 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_5.l.r.v).add T4_5.r.r.v).add T5_2.l.r.v) T1_3.l.l T2_0.r.r T3_5.l.r T4_5.r.r T5_2.l.r ([0, 13, 21, 115571873284902822, 8177328166956574, 21, 21, 43382338036489854, 7930934684855558, 7169398672895862, 7768619355753966, 7090233911488094, 21, 13, 8116486238305382, 7846973102796182, 8503660275940382, 13, 21, 7653338873269334, 8221927744408370, 7381299972517294, 8002454965337198, 7293184423963830, 7821886005341106] ++ tail) = some tail from by
      intro tail
      rfl) suffix2037
  | decide +kernel

theorem ok_root_5_5_2_b10_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_5.l.l.v).add T4_5.r.l.v).add T5_2.l.l.v) T1_3.l.r T2_0.r.l T3_5.l.l T4_5.r.l T5_2.l.l suffix2037 = some suffix2038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_5.l.l.v).add T4_5.r.l.v).add T5_2.l.l.v) T1_3.l.r T2_0.r.l T3_5.l.l T4_5.r.l T5_2.l.l ([2300446613926136290] ++ tail) = some tail from by
      intro tail
      rfl) suffix2038
  | decide +kernel

theorem ok_root_5_5_2_b10_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_5.l.l.v).add T4_5.r.l.v).add T5_2.l.r.v) T1_3.l.r T2_0.r.l T3_5.l.l T4_5.r.l T5_2.l.r suffix2038 = some suffix2039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_5.l.l.v).add T4_5.r.l.v).add T5_2.l.r.v) T1_3.l.r T2_0.r.l T3_5.l.l T4_5.r.l T5_2.l.r ([1625796148675664354] ++ tail) = some tail from by
      intro tail
      rfl) suffix2039
  | decide +kernel

theorem ok_root_5_5_2_b10_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_5.l.l.v).add T4_5.r.r.v).add T5_2.l.l.v) T1_3.l.r T2_0.r.l T3_5.l.l T4_5.r.r T5_2.l.l suffix2039 = some suffix2069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_5.l.l.v).add T4_5.r.r.v).add T5_2.l.l.v) T1_3.l.r T2_0.r.l T3_5.l.l T4_5.r.r T5_2.l.l ([0, 13, 1553737721812491218, 715, 3953588777741456974, 13, 13, 13, 715, 13, 728638860744989974, 715, 715, 13, 13, 13, 715, 2722656704679744762, 2156021891683325570, 4348007861222682630, 3164722929711715174, 1841020297877132594, 3798568174200741894, 3173989382541545582, 1696285482956101626, 3316244102932452278, 2533761722762663330, 1255064463921387394, 2928977991458530182, 2308669556966560802] ++ tail) = some tail from by
      intro tail
      rfl) suffix2069
  | decide +kernel

theorem ok_root_5_5_2_b10_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_5.l.l.v).add T4_5.r.r.v).add T5_2.l.r.v) T1_3.l.r T2_0.r.l T3_5.l.l T4_5.r.r T5_2.l.r suffix2069 = some suffix2096 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_5.l.l.v).add T4_5.r.r.v).add T5_2.l.r.v) T1_3.l.r T2_0.r.l T3_5.l.l T4_5.r.r T5_2.l.r ([0, 1517473349129738762, 5, 2508335875876722554, 17, 1053839635815594418, 17, 2913825272648590890, 17, 1080087958985382610, 2701061594854464222, 5, 377833971699948346, 5, 2368194912987388202, 1454072046878201922, 5, 2561553106697459042, 5, 1697055183655147154, 5, 2426647376820179986, 17, 5, 1318423099095390170, 1957855278724552170, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2096
  | decide +kernel

theorem ok_root_5_5_2_b10_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_5.l.r.v).add T4_5.r.l.v).add T5_2.l.l.v) T1_3.l.r T2_0.r.l T3_5.l.r T4_5.r.l T5_2.l.l suffix2096 = some suffix2097 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_5.l.r.v).add T4_5.r.l.v).add T5_2.l.l.v) T1_3.l.r T2_0.r.l T3_5.l.r T4_5.r.l T5_2.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2097
  | decide +kernel

theorem ok_root_5_5_2_b10_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_5.l.r.v).add T4_5.r.l.v).add T5_2.l.r.v) T1_3.l.r T2_0.r.l T3_5.l.r T4_5.r.l T5_2.l.r suffix2097 = some suffix2098 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_5.l.r.v).add T4_5.r.l.v).add T5_2.l.r.v) T1_3.l.r T2_0.r.l T3_5.l.r T4_5.r.l T5_2.l.r ([963767033748363386] ++ tail) = some tail from by
      intro tail
      rfl) suffix2098
  | decide +kernel

theorem ok_root_5_5_2_b10_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_5.l.r.v).add T4_5.r.r.v).add T5_2.l.l.v) T1_3.l.r T2_0.r.l T3_5.l.r T4_5.r.r T5_2.l.l suffix2098 = some suffix2113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_5.l.r.v).add T4_5.r.r.v).add T5_2.l.l.v) T1_3.l.r T2_0.r.l T3_5.l.r T4_5.r.r T5_2.l.l ([0, 13, 13, 13, 13, 13, 13, 13, 13, 1453079760851617682, 13, 13, 13, 2804583738117033990, 2002450732783596366] ++ tail) = some tail from by
      intro tail
      rfl) suffix2113
  | decide +kernel

theorem ok_root_5_5_2_b10_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_5.l.r.v).add T4_5.r.r.v).add T5_2.l.r.v) T1_3.l.r T2_0.r.l T3_5.l.r T4_5.r.r T5_2.l.r suffix2113 = some suffix2141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_5.l.r.v).add T4_5.r.r.v).add T5_2.l.r.v) T1_3.l.r T2_0.r.l T3_5.l.r T4_5.r.r T5_2.l.r ([0, 13, 17, 1868990962136462618, 17, 17, 17, 1535724147762078662, 17, 13, 17, 567451074588448666, 999507474753001394, 13, 17, 279017898931930762, 17, 1337074922584806778, 17, 2219833543683478022, 17, 1949872386937778182, 17, 881780540791854946, 1633820346253579458, 17, 1152322111818175214, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2141
  | decide +kernel

theorem ok_root_5_5_2_b10_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_5.l.l.v).add T4_5.r.l.v).add T5_2.l.l.v) T1_3.l.r T2_0.r.r T3_5.l.l T4_5.r.l T5_2.l.l suffix2141 = some suffix2141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_5.l.l.v).add T4_5.r.l.v).add T5_2.l.l.v) T1_3.l.r T2_0.r.r T3_5.l.l T4_5.r.l T5_2.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2141
  | decide +kernel

theorem ok_root_5_5_2_b10_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_5.l.l.v).add T4_5.r.l.v).add T5_2.l.r.v) T1_3.l.r T2_0.r.r T3_5.l.l T4_5.r.l T5_2.l.r suffix2141 = some suffix2141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_5.l.l.v).add T4_5.r.l.v).add T5_2.l.r.v) T1_3.l.r T2_0.r.r T3_5.l.l T4_5.r.l T5_2.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2141
  | decide +kernel

theorem ok_root_5_5_2_b10_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_5.l.l.v).add T4_5.r.r.v).add T5_2.l.l.v) T1_3.l.r T2_0.r.r T3_5.l.l T4_5.r.r T5_2.l.l suffix2141 = some suffix2154 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_5.l.l.v).add T4_5.r.r.v).add T5_2.l.l.v) T1_3.l.r T2_0.r.r T3_5.l.l T4_5.r.r T5_2.l.l ([0, 394805733167734166, 2360991050716646058, 1605869592796732186, 13, 13, 1159880738897443490, 1955526900815473538, 1308218936151514082, 907310144764451754, 2676495650312779306, 2146144377620141850, 1803870703464748658] ++ tail) = some tail from by
      intro tail
      rfl) suffix2154
  | decide +kernel

theorem ok_root_5_5_2_b10_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_5.l.l.v).add T4_5.r.r.v).add T5_2.l.r.v) T1_3.l.r T2_0.r.r T3_5.l.l T4_5.r.r T5_2.l.r suffix2154 = some suffix2162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_5.l.l.v).add T4_5.r.r.v).add T5_2.l.r.v) T1_3.l.r T2_0.r.r T3_5.l.l T4_5.r.r T5_2.l.r ([0, 1534446115334658514, 107143305875168262, 962651510506789362, 1174488307761944882, 5, 764110643061070562, 1651320280401844018] ++ tail) = some tail from by
      intro tail
      rfl) suffix2162
  | decide +kernel

theorem ok_root_5_5_2_b10_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_5.l.r.v).add T4_5.r.l.v).add T5_2.l.l.v) T1_3.l.r T2_0.r.r T3_5.l.r T4_5.r.l T5_2.l.l suffix2162 = some suffix2162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_5.l.r.v).add T4_5.r.l.v).add T5_2.l.l.v) T1_3.l.r T2_0.r.r T3_5.l.r T4_5.r.l T5_2.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2162
  | decide +kernel

theorem ok_root_5_5_2_b10_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_5.l.r.v).add T4_5.r.l.v).add T5_2.l.r.v) T1_3.l.r T2_0.r.r T3_5.l.r T4_5.r.l T5_2.l.r suffix2162 = some suffix2162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_5.l.r.v).add T4_5.r.l.v).add T5_2.l.r.v) T1_3.l.r T2_0.r.r T3_5.l.r T4_5.r.l T5_2.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2162
  | decide +kernel

theorem ok_root_5_5_2_b10_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_5.l.r.v).add T4_5.r.r.v).add T5_2.l.l.v) T1_3.l.r T2_0.r.r T3_5.l.r T4_5.r.r T5_2.l.l suffix2162 = some suffix2164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_5.l.r.v).add T4_5.r.r.v).add T5_2.l.l.v) T1_3.l.r T2_0.r.r T3_5.l.r T4_5.r.r T5_2.l.l ([0, 916633204505012690] ++ tail) = some tail from by
      intro tail
      rfl) suffix2164
  | decide +kernel

theorem ok_root_5_5_2_b10_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_5.l.r.v).add T4_5.r.r.v).add T5_2.l.r.v) T1_3.l.r T2_0.r.r T3_5.l.r T4_5.r.r T5_2.l.r suffix2164 = some suffix2176 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_5.l.r.v).add T4_5.r.r.v).add T5_2.l.r.v) T1_3.l.r T2_0.r.r T3_5.l.r T4_5.r.r T5_2.l.r ([0, 13, 26236705371625994, 674799795595909386, 7993178889050402, 8557202029746362, 7619989154749242, 485332003609123322, 8047028634630626, 1255153004252763802, 5, 962801830067181202] ++ tail) = some tail from by
      intro tail
      rfl) suffix2176
  | decide +kernel

theorem ok_root_5_5_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_5.l.v).add T4_5.r.v).add T5_2.l.v) T1_3.l T2_0.r T3_5.l T4_5.r T5_2.l suffix1817 = some suffix2176 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_3.l T2_0.r T3_5.l T4_5.r T5_2.l suffix1818 = some suffix2176
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2037)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1950)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1886)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1820)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1819)
            · exact ok_root_5_5_2_b10_b0
            · exact ok_root_5_5_2_b10_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1853)
            · exact ok_root_5_5_2_b10_b2
            · exact ok_root_5_5_2_b10_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1888)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1887)
            · exact ok_root_5_5_2_b10_b4
            · exact ok_root_5_5_2_b10_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1917)
            · exact ok_root_5_5_2_b10_b6
            · exact ok_root_5_5_2_b10_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1997)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1951)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1951)
            · exact ok_root_5_5_2_b10_b8
            · exact ok_root_5_5_2_b10_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1976)
            · exact ok_root_5_5_2_b10_b10
            · exact ok_root_5_5_2_b10_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1997)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1997)
            · exact ok_root_5_5_2_b10_b12
            · exact ok_root_5_5_2_b10_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2012)
            · exact ok_root_5_5_2_b10_b14
            · exact ok_root_5_5_2_b10_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2141)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2096)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2039)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2038)
            · exact ok_root_5_5_2_b10_b16
            · exact ok_root_5_5_2_b10_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2069)
            · exact ok_root_5_5_2_b10_b18
            · exact ok_root_5_5_2_b10_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2098)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2097)
            · exact ok_root_5_5_2_b10_b20
            · exact ok_root_5_5_2_b10_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2113)
            · exact ok_root_5_5_2_b10_b22
            · exact ok_root_5_5_2_b10_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2162)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2141)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2141)
            · exact ok_root_5_5_2_b10_b24
            · exact ok_root_5_5_2_b10_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2154)
            · exact ok_root_5_5_2_b10_b26
            · exact ok_root_5_5_2_b10_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2162)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2162)
            · exact ok_root_5_5_2_b10_b28
            · exact ok_root_5_5_2_b10_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2164)
            · exact ok_root_5_5_2_b10_b30
            · exact ok_root_5_5_2_b10_b31

theorem ok_root_5_5_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_5.l.v).add T4_5.r.v).add T5_2.r.v) T1_3.l T2_0.r T3_5.l T4_5.r T5_2.r suffix2176 = some suffix2186 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_5.l.v).add T4_5.r.v).add T5_2.r.v) T1_3.l T2_0.r T3_5.l T4_5.r T5_2.r ([0, 1733882937470851874, 17, 17, 738588288058662110, 8838023127890626, 17, 17, 5, 747244434847963026] ++ tail) = some tail from by
      intro tail
      rfl) suffix2186
  | decide +kernel

theorem ok_root_5_5_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_5.r.v).add T4_5.l.v).add T5_2.l.v) T1_3.l T2_0.r T3_5.r T4_5.l T5_2.l suffix2186 = some suffix2186 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_5.r.v).add T4_5.l.v).add T5_2.l.v) T1_3.l T2_0.r T3_5.r T4_5.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2186
  | decide +kernel

theorem ok_root_5_5_2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_5.r.v).add T4_5.l.v).add T5_2.r.v) T1_3.l T2_0.r T3_5.r T4_5.l T5_2.r suffix2186 = some suffix2186 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_5.r.v).add T4_5.l.v).add T5_2.r.v) T1_3.l T2_0.r T3_5.r T4_5.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2186
  | decide +kernel

theorem ok_root_5_5_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_5.r.v).add T4_5.r.v).add T5_2.l.v) T1_3.l T2_0.r T3_5.r T4_5.r T5_2.l suffix2186 = some suffix2197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_5.r.v).add T4_5.r.v).add T5_2.l.v) T1_3.l T2_0.r T3_5.r T4_5.r T5_2.l ([0, 13, 13, 495391636816906394, 8950590498342522, 718834321534941898, 8080391393348098, 21, 13, 1161925769574171638, 8714655926126050] ++ tail) = some tail from by
      intro tail
      rfl) suffix2197
  | decide +kernel

theorem ok_root_5_5_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_5.r.v).add T4_5.r.v).add T5_2.r.v) T1_3.l T2_0.r T3_5.r T4_5.r T5_2.r suffix2197 = some suffix2204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_5.r.v).add T4_5.r.v).add T5_2.r.v) T1_3.l T2_0.r T3_5.r T4_5.r T5_2.r ([0, 17, 17, 8389448347175154, 21, 17, 8882863437428250] ++ tail) = some tail from by
      intro tail
      rfl) suffix2204
  | decide +kernel

theorem ok_root_5_5_2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.l.v) T1_3.r T2_0.l T3_5.l T4_5.l T5_2.l suffix2204 = some suffix2205 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.l.v) T1_3.r T2_0.l T3_5.l T4_5.l T5_2.l ([3629879343087359474] ++ tail) = some tail from by
      intro tail
      rfl) suffix2205
  | decide +kernel

theorem ok_root_5_5_2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.r.v) T1_3.r T2_0.l T3_5.l T4_5.l T5_2.r suffix2205 = some suffix2206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.r.v) T1_3.r T2_0.l T3_5.l T4_5.l T5_2.r ([2427252726875297522] ++ tail) = some tail from by
      intro tail
      rfl) suffix2206
  | decide +kernel

theorem ok_root_5_5_2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_5.l.v).add T4_5.r.v).add T5_2.l.v) T1_3.r T2_0.l T3_5.l T4_5.r T5_2.l suffix2206 = some suffix2218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_5.l.v).add T4_5.r.v).add T5_2.l.v) T1_3.r T2_0.l T3_5.l T4_5.r T5_2.l ([0, 3746991178143805958, 17, 3908857401256722438, 17, 3372972739152319406, 2652371290236655026, 4215040543794900998, 3247013729866355478, 2220271965347107858, 3255545373738041350, 2715668190457295182] ++ tail) = some tail from by
      intro tail
      rfl) suffix2218
  | decide +kernel


end MUB6Joint.Seed0Native.Slab03_00
