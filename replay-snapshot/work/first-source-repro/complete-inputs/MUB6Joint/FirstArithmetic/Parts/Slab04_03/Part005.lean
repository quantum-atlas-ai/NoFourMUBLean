import MUB6Joint.FirstArithmetic.Parts.Slab04_03.Part004

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab04_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_1_11_11_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_1.r.v).add T4_11.l.v).add T5_11.l.v) T1_4.r T2_3.r T3_1.r T4_11.l T5_11.l suffix4706 = some suffix4706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_1.r.v).add T4_11.l.v).add T5_11.l.v) T1_4.r T2_3.r T3_1.r T4_11.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4706
  | decide +kernel

theorem ok_root_1_11_11_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_1.r.v).add T4_11.l.v).add T5_11.r.v) T1_4.r T2_3.r T3_1.r T4_11.l T5_11.r suffix4706 = some suffix4706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_1.r.v).add T4_11.l.v).add T5_11.r.v) T1_4.r T2_3.r T3_1.r T4_11.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4706
  | decide +kernel

theorem ok_root_1_11_11_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_1.r.v).add T4_11.r.v).add T5_11.l.v) T1_4.r T2_3.r T3_1.r T4_11.r T5_11.l suffix4706 = some suffix4707 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_1.r.v).add T4_11.r.v).add T5_11.l.v) T1_4.r T2_3.r T3_1.r T4_11.r T5_11.l ([3381162720488331658] ++ tail) = some tail from by
      intro tail
      rfl) suffix4707
  | decide +kernel

theorem ok_root_1_11_11_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_1.r.v).add T4_11.r.v).add T5_11.r.v) T1_4.r T2_3.r T3_1.r T4_11.r T5_11.r suffix4707 = some suffix4708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_1.r.v).add T4_11.r.v).add T5_11.r.v) T1_4.r T2_3.r T3_1.r T4_11.r T5_11.r ([3871283690912230178] ++ tail) = some tail from by
      intro tail
      rfl) suffix4708
  | decide +kernel

theorem ok_root_1_11_11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_4.v).add T2_3.v).add T3_1.v).add T4_11.v).add T5_11.v) T1_4 T2_3 T3_1 T4_11 T5_11 suffix4417 = some suffix4708 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_4 T2_3 T3_1 T4_11 T5_11 suffix4418 = some suffix4708
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix4473)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4438)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4437)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4419)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4419)
            · exact ok_root_1_11_11_b0
            · exact ok_root_1_11_11_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4434)
            · exact ok_root_1_11_11_b2
            · exact ok_root_1_11_11_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4437)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4437)
            · exact ok_root_1_11_11_b4
            · exact ok_root_1_11_11_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4438)
            · exact ok_root_1_11_11_b6
            · exact ok_root_1_11_11_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4472)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4438)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4438)
            · exact ok_root_1_11_11_b8
            · exact ok_root_1_11_11_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4470)
            · exact ok_root_1_11_11_b10
            · exact ok_root_1_11_11_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4472)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4472)
            · exact ok_root_1_11_11_b12
            · exact ok_root_1_11_11_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4473)
            · exact ok_root_1_11_11_b14
            · exact ok_root_1_11_11_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4486)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4486)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4473)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4473)
            · exact ok_root_1_11_11_b16
            · exact ok_root_1_11_11_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4483)
            · exact ok_root_1_11_11_b18
            · exact ok_root_1_11_11_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4486)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4486)
            · exact ok_root_1_11_11_b20
            · exact ok_root_1_11_11_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4486)
            · exact ok_root_1_11_11_b22
            · exact ok_root_1_11_11_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4706)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4486)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4486)
            · exact ok_root_1_11_11_b24
            · exact ok_root_1_11_11_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4636)
            · exact ok_root_1_11_11_b26
            · exact ok_root_1_11_11_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4706)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4706)
            · exact ok_root_1_11_11_b28
            · exact ok_root_1_11_11_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4707)
            · exact ok_root_1_11_11_b30
            · exact ok_root_1_11_11_b31

theorem ok_root_1_11 : run_root_1 T4_11 suffix4406 = some suffix4708 := by
  have h12 : allH [] run_root_1_11 suffix4708 = some suffix4708 := rfl
  have h11 := prepend (f := run_root_1_11) ok_root_1_11_11 h12
  have h10 := prepend (f := run_root_1_11) ok_root_1_11_10 h11
  have h9 := prepend (f := run_root_1_11) ok_root_1_11_9 h10
  have h8 := prepend (f := run_root_1_11) ok_root_1_11_8 h9
  have h7 := prepend (f := run_root_1_11) ok_root_1_11_7 h8
  have h6 := prepend (f := run_root_1_11) ok_root_1_11_6 h7
  have h5 := prepend (f := run_root_1_11) ok_root_1_11_5 h6
  have h4 := prepend (f := run_root_1_11) ok_root_1_11_4 h5
  have h3 := prepend (f := run_root_1_11) ok_root_1_11_3 h4
  have h2 := prepend (f := run_root_1_11) ok_root_1_11_2 h3
  have h1 := prepend (f := run_root_1_11) ok_root_1_11_1 h2
  have h0 := prepend (f := run_root_1_11) ok_root_1_11_0 h1
  exact h0

theorem ok_root_1 : run_root T3_1 suffix2958 = some suffix4708 := by
  have h12 : allH [] run_root_1 suffix4708 = some suffix4708 := rfl
  have h11 := prepend (f := run_root_1) ok_root_1_11 h12
  have h10 := prepend (f := run_root_1) ok_root_1_10 h11
  have h9 := prepend (f := run_root_1) ok_root_1_9 h10
  have h8 := prepend (f := run_root_1) ok_root_1_8 h9
  have h7 := prepend (f := run_root_1) ok_root_1_7 h8
  have h6 := prepend (f := run_root_1) ok_root_1_6 h7
  have h5 := prepend (f := run_root_1) ok_root_1_5 h6
  have h4 := prepend (f := run_root_1) ok_root_1_4 h5
  have h3 := prepend (f := run_root_1) ok_root_1_3 h4
  have h2 := prepend (f := run_root_1) ok_root_1_2 h3
  have h1 := prepend (f := run_root_1) ok_root_1_1 h2
  have h0 := prepend (f := run_root_1) ok_root_1_0 h1
  exact h0

theorem ok_root_2 : run_root T3_2 suffix4708 = some suffix4722 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([3397367791943494010, 0, 0, 1318266062232203326, 0, 0, 3636622979309589730, 0, 0, 0, 0, 1291853612055743758, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4722
  | decide +kernel

noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_4.v).add T2_3.v).add T3_3.v).add v.v) T1_4 T2_3 T3_3 v L5

noncomputable def run_root_3_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_4.v).add T2_3.v).add T3_3.v).add T4_0.v).add v.v) T1_4 T2_3 T3_3 T4_0 v

theorem ok_root_3_0_0 : run_root_3_0 T5_0 suffix4722 = some suffix4722 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4722
  | decide +kernel

theorem ok_root_3_0_1 : run_root_3_0 T5_1 suffix4722 = some suffix4722 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4722
  | decide +kernel

theorem ok_root_3_0_2 : run_root_3_0 T5_2 suffix4722 = some suffix4722 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4722
  | decide +kernel

theorem ok_root_3_0_3 : run_root_3_0 T5_3 suffix4722 = some suffix4722 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4722
  | decide +kernel

theorem ok_root_3_0_4 : run_root_3_0 T5_4 suffix4722 = some suffix4723 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_4 ([3922640503710334174] ++ tail) = some tail from by
      intro tail
      rfl) suffix4723
  | decide +kernel

theorem ok_root_3_0_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_3.l.v).add T4_0.l.v).add T5_5.l.v) T1_4.l T2_3.l T3_3.l T4_0.l T5_5.l suffix4724 = some suffix4726 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_3.l.v).add T4_0.l.v).add T5_5.l.v) T1_4.l T2_3.l T3_3.l T4_0.l T5_5.l ([0, 3433159091939401718] ++ tail) = some tail from by
      intro tail
      rfl) suffix4726
  | decide +kernel

theorem ok_root_3_0_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_3.l.v).add T4_0.l.v).add T5_5.r.v) T1_4.l T2_3.l T3_3.l T4_0.l T5_5.r suffix4726 = some suffix4797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_3.l.v).add T4_0.l.v).add T5_5.r.v) T1_4.l T2_3.l T3_3.l T4_0.l T5_5.r ([0, 926769560168161006, 7645241749502418, 0, 2857657114068991366, 1097286222620597082, 3473212307884163070, 815, 986997064585968242, 1767636591330720926, 4004021869466664958, 2090053739271421454, 1684448436604107522, 1903518517042894882, 3199534862238587546, 1983923603635968066, 1704023205619955634, 5, 3725945844738423658, 2514803078738213090, 2135946814707202090, 0, 21, 21, 6523649841610190, 21, 21, 21, 7204978082879570, 21, 815, 21, 21, 21, 530373639120352642, 21, 457634794944066842, 21, 583005689496991090, 21, 1061371998954845706, 21, 1078604026561426882, 7091020801880942, 1032952415915079146, 21, 14519424555939754, 7144362043316674, 2027329542523190274, 0, 862203073315993890, 21, 914747368694348130, 6080629367551466, 905405678212872290, 21, 5, 2080669790023498226, 257248993795372530, 21, 5, 1740105646197438050, 502020881053119398, 5, 21, 5, 644478538119903042, 2506218014982568010, 1096732594160006378, 1077847486040634810, 1569013163188286650] ++ tail) = some tail from by
      intro tail
      rfl) suffix4797
  | decide +kernel

theorem ok_root_3_0_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_3.l.v).add T4_0.r.v).add T5_5.l.v) T1_4.l T2_3.l T3_3.l T4_0.r T5_5.l suffix4797 = some suffix4797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_3.l.v).add T4_0.r.v).add T5_5.l.v) T1_4.l T2_3.l T3_3.l T4_0.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4797
  | decide +kernel

theorem ok_root_3_0_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_3.l.v).add T4_0.r.v).add T5_5.r.v) T1_4.l T2_3.l T3_3.l T4_0.r T5_5.r suffix4797 = some suffix4797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_3.l.v).add T4_0.r.v).add T5_5.r.v) T1_4.l T2_3.l T3_3.l T4_0.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4797
  | decide +kernel

theorem ok_root_3_0_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_3.r.v).add T4_0.l.v).add T5_5.l.v) T1_4.l T2_3.l T3_3.r T4_0.l T5_5.l suffix4797 = some suffix4802 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_3.r.v).add T4_0.l.v).add T5_5.l.v) T1_4.l T2_3.l T3_3.r T4_0.l T5_5.l ([0, 3634410570510117950, 17, 4184358631731927402, 3832569083752093618] ++ tail) = some tail from by
      intro tail
      rfl) suffix4802
  | decide +kernel

theorem ok_root_3_0_5_b5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_5.r.l.v) T1_4.l.l T2_3.l.l T3_3.r.l T4_0.l.l T5_5.r.l suffix4803 = some suffix4830 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_5.r.l.v) T1_4.l.l T2_3.l.l T3_3.r.l T4_0.l.l T5_5.r.l ([0, 3562353268126928494, 1103, 1594280430561114658, 3368699309261368382, 1019, 2080669877238581658, 3670440011153091934, 1103, 2143719842215172634, 17, 1103, 17, 3968194645174328326, 1103, 3287632210336594578, 1883054983541159874, 3778525913364073234, 1019, 3170539947135359450, 2224784215243036658, 4345978490600447054, 1103, 2359979438835234890, 3787533421604801234, 1103, 2549043628457777234] ++ tail) = some tail from by
      intro tail
      rfl) suffix4830
  | decide +kernel

theorem ok_root_3_0_5_b5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_5.r.r.v) T1_4.l.l T2_3.l.l T3_3.r.l T4_0.l.l T5_5.r.r suffix4830 = some suffix4863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_5.r.r.v) T1_4.l.l T2_3.l.l T3_3.r.l T4_0.l.l T5_5.r.r ([0, 783, 21, 293435494261610338, 21, 783, 5782391778362778, 797144396799518618, 21, 815, 5949109230765514, 698064732367042538, 21, 1103, 185244937362179522, 1432151917859727378, 428262901458822690, 783, 6792546578953086, 717287442834355546, 21, 783, 339408618039272374, 1076850482673546650, 519191731392140410, 815, 815, 1104047375015474618, 402203256110584906, 1103, 546024591113540510, 1468179993736009234, 707881215347479682] ++ tail) = some tail from by
      intro tail
      rfl) suffix4863
  | decide +kernel

theorem ok_root_3_0_5_b5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_5.r.l.v) T1_4.l.l T2_3.l.l T3_3.r.l T4_0.l.r T5_5.r.l suffix4863 = some suffix4864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_5.r.l.v) T1_4.l.l T2_3.l.l T3_3.r.l T4_0.l.r T5_5.r.l ([1981589861151676522] ++ tail) = some tail from by
      intro tail
      rfl) suffix4864
  | decide +kernel

theorem ok_root_3_0_5_b5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_5.r.r.v) T1_4.l.l T2_3.l.l T3_3.r.l T4_0.l.r T5_5.r.r suffix4864 = some suffix4865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_5.r.r.v) T1_4.l.l T2_3.l.l T3_3.r.l T4_0.l.r T5_5.r.r ([797257921409554050] ++ tail) = some tail from by
      intro tail
      rfl) suffix4865
  | decide +kernel

theorem ok_root_3_0_5_b5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_5.r.l.v) T1_4.l.l T2_3.l.l T3_3.r.r T4_0.l.l T5_5.r.l suffix4865 = some suffix4879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_5.r.l.v) T1_4.l.l T2_3.l.l T3_3.r.r T4_0.l.l T5_5.r.l ([0, 17, 2576066497254083082, 17, 17, 17, 3526325133312813626, 1019, 2467979282038360090, 2846282268855568498, 17, 2945361125382269098, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4879
  | decide +kernel

theorem ok_root_3_0_5_b5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_5.r.r.v) T1_4.l.l T2_3.l.l T3_3.r.r T4_0.l.l T5_5.r.r suffix4879 = some suffix4908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_5.r.r.v) T1_4.l.l T2_3.l.l T3_3.r.r T4_0.l.l T5_5.r.r ([0, 1468181509539022874, 455549064912659938, 1468181015685359586, 599443912576714282, 1963577519812307010, 887349649329645098, 1954570079817508978, 698066386112718362, 17, 878209787016865402, 17, 1369102661460092602, 1019, 708110592370164742, 1504209280464553490, 806916787461334194, 2017620337635821162, 1067844859670635602, 1927547971460155058, 9, 1103, 941699819056735230, 1909533263621154482, 1004582710115620034, 2323865004511880946, 1360095161885344906, 17, 1396123507849127250] ++ tail) = some tail from by
      intro tail
      rfl) suffix4908
  | decide +kernel

theorem ok_root_3_0_5_b5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_5.r.l.v) T1_4.l.l T2_3.l.l T3_3.r.r T4_0.l.r T5_5.r.l suffix4908 = some suffix4909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_5.r.l.v) T1_4.l.l T2_3.l.l T3_3.r.r T4_0.l.r T5_5.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4909
  | decide +kernel

theorem ok_root_3_0_5_b5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_5.r.r.v) T1_4.l.l T2_3.l.l T3_3.r.r T4_0.l.r T5_5.r.r suffix4909 = some suffix4910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_5.r.r.v) T1_4.l.l T2_3.l.l T3_3.r.r T4_0.l.r T5_5.r.r ([1639317105850627642] ++ tail) = some tail from by
      intro tail
      rfl) suffix4910
  | decide +kernel

theorem ok_root_3_0_5_b5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_5.r.l.v) T1_4.l.l T2_3.l.r T3_3.r.l T4_0.l.l T5_5.r.l suffix4910 = some suffix4920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_5.r.l.v) T1_4.l.l T2_3.l.r T3_3.r.l T4_0.l.l T5_5.r.l ([0, 2945360978489641810, 2936354157518744170, 3413734128640399762, 2783230258965092522, 17, 3206569491017181450, 17, 5, 3404728011766769962] ++ tail) = some tail from by
      intro tail
      rfl) suffix4920
  | decide +kernel

theorem ok_root_3_0_5_b5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_5.r.r.v) T1_4.l.l T2_3.l.r T3_3.r.l T4_0.l.l T5_5.r.r suffix4920 = some suffix4951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_5.r.r.v) T1_4.l.l T2_3.l.r T3_3.r.l T4_0.l.l T5_5.r.r ([0, 815, 4986319431546290, 1531230757181413474, 21, 2080670598432262338, 761116462766843450, 1927547859233376354, 905231114022364818, 2368900664776370498, 1013317680611186298, 1076367590331586226, 2522023275620976882, 1612296551125387002, 1558252956366497570, 815, 815, 1666531324074128962, 653828759870133290, 1103, 860476326723212110, 2017619276528416458, 977472790644446338, 2648122879828235986, 1279591947916276646, 5, 1180204678479082618, 2711173927554602810, 1666339201562874970, 2422943337040475978, 1585274073413760322] ++ tail) = some tail from by
      intro tail
      rfl) suffix4951
  | decide +kernel

theorem ok_root_3_0_5_b5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_5.r.l.v) T1_4.l.l T2_3.l.r T3_3.r.l T4_0.l.r T5_5.r.l suffix4951 = some suffix4951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_5.r.l.v) T1_4.l.l T2_3.l.r T3_3.r.l T4_0.l.r T5_5.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4951
  | decide +kernel

theorem ok_root_3_0_5_b5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_5.r.r.v) T1_4.l.l T2_3.l.r T3_3.r.l T4_0.l.r T5_5.r.r suffix4951 = some suffix4952 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_5.r.r.v) T1_4.l.l T2_3.l.r T3_3.r.l T4_0.l.r T5_5.r.r ([1378108267132696178] ++ tail) = some tail from by
      intro tail
      rfl) suffix4952
  | decide +kernel

theorem ok_root_3_0_5_b5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_5.r.l.v) T1_4.l.l T2_3.l.r T3_3.r.r T4_0.l.l T5_5.r.l suffix4952 = some suffix4953 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_5.r.l.v) T1_4.l.l T2_3.l.r T3_3.r.r T4_0.l.l T5_5.r.l ([2747202802000119682] ++ tail) = some tail from by
      intro tail
      rfl) suffix4953
  | decide +kernel

theorem ok_root_3_0_5_b5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_5.r.r.v) T1_4.l.l T2_3.l.r T3_3.r.r T4_0.l.l T5_5.r.r suffix4953 = some suffix4970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_5.r.r.v) T1_4.l.l T2_3.l.r T3_3.r.r T4_0.l.l T5_5.r.r ([0, 2323865111445547178, 1423145624825800402, 17, 1828469582497621810, 1963577373486303050, 2440958302510294794, 1432152420714972274, 17, 1432152021291554122, 17, 1864498122053887338, 17, 2756210241705764722, 2026627437796607330, 1909533529791743474, 2251807543576217090] ++ tail) = some tail from by
      intro tail
      rfl) suffix4970
  | decide +kernel

theorem ok_root_3_0_5_b5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_5.r.l.v) T1_4.l.l T2_3.l.r T3_3.r.r T4_0.l.r T5_5.r.l suffix4970 = some suffix4970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_5.r.l.v) T1_4.l.l T2_3.l.r T3_3.r.r T4_0.l.r T5_5.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4970
  | decide +kernel

theorem ok_root_3_0_5_b5_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_5.r.r.v) T1_4.l.l T2_3.l.r T3_3.r.r T4_0.l.r T5_5.r.r suffix4970 = some suffix4971 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_5.r.r.v) T1_4.l.l T2_3.l.r T3_3.r.r T4_0.l.r T5_5.r.r ([1927547627628541514] ++ tail) = some tail from by
      intro tail
      rfl) suffix4971
  | decide +kernel

theorem ok_root_3_0_5_b5_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_5.r.l.v) T1_4.l.r T2_3.l.l T3_3.r.l T4_0.l.l T5_5.r.l suffix4971 = some suffix4998 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_5.r.l.v) T1_4.l.r T2_3.l.l T3_3.r.l T4_0.l.l T5_5.r.l ([0, 3451428578551912610, 2523968531146331690, 13, 2226194506275878434, 4274113964981139714, 1035, 3517315971981113426, 2432353435035629042, 3887820345226017034, 2928844042559026826, 2541108053659350666, 4345978585786022210, 1103, 3571359673946364058, 2774257810991478378, 13, 2632485930660451682, 13, 3671814689567430394, 2901936665775830106, 13, 2577264265576576226, 5, 4058697646758303538, 3198831442352141522, 2829188956522804546] ++ tail) = some tail from by
      intro tail
      rfl) suffix4998
  | decide +kernel

theorem ok_root_3_0_5_b5_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_5.r.r.v) T1_4.l.r T2_3.l.l T3_3.r.l T4_0.l.l T5_5.r.r suffix4998 = some suffix5030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_5.r.r.v) T1_4.l.r T2_3.l.l T3_3.r.l T4_0.l.l T5_5.r.r ([0, 1317382519171052406, 412458727480594878, 1271783710626149426, 592074998533649158, 1103, 691040476781326854, 1388090604948198374, 807729352324723502, 1776336470580130822, 727350104381452742, 1622730392974914714, 762877532839080670, 1103, 906773505783861686, 1729933288119727162, 987486352276411158, 1813103555414848246, 998163627854786870, 13, 997671115490849334, 1884501906651345446, 1033647595622133910, 1757943814930035494, 1087251012269232646, 2119049417263674198, 1317637829265715598, 5, 2235439801455080102, 1326056167348105382, 2036885645481210758, 1280597950136840686] ++ tail) = some tail from by
      intro tail
      rfl) suffix5030
  | decide +kernel

theorem ok_root_3_0_5_b5_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_5.r.l.v) T1_4.l.r T2_3.l.l T3_3.r.l T4_0.l.r T5_5.r.l suffix5030 = some suffix5031 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_5.r.l.v) T1_4.l.r T2_3.l.l T3_3.r.l T4_0.l.r T5_5.r.l ([2432019149384316506] ++ tail) = some tail from by
      intro tail
      rfl) suffix5031
  | decide +kernel

theorem ok_root_3_0_5_b5_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_5.r.r.v) T1_4.l.r T2_3.l.l T3_3.r.l T4_0.l.r T5_5.r.r suffix5031 = some suffix5032 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_5.r.r.v) T1_4.l.r T2_3.l.l T3_3.r.l T4_0.l.r T5_5.r.r ([1468759677134115970] ++ tail) = some tail from by
      intro tail
      rfl) suffix5032
  | decide +kernel

theorem ok_root_3_0_5_b5_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_5.r.l.v) T1_4.l.r T2_3.l.l T3_3.r.r T4_0.l.l T5_5.r.l suffix5032 = some suffix5062 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_5.r.l.v) T1_4.l.r T2_3.l.l T3_3.r.r T4_0.l.l T5_5.r.l ([0, 3868597906280736970, 1035, 3332669533896931418, 2621100948125505130, 3616397057367410858, 3026425747362907850, 2720180783903737586, 3850583765217609962, 1035, 17, 2810252338243294962, 17, 3134512198238996274, 17, 4409028611999151770, 3234090908349625254, 3625402577962464962, 2801507961564820610, 3904626772279301914, 3278626605264852082, 17, 2873302570233099586, 4300942761755596578, 3526482102407132226, 3643417362700048178, 3044438681696834818, 3868598181183874922, 3368698786392274242, 2990396332016162266] ++ tail) = some tail from by
      intro tail
      rfl) suffix5062
  | decide +kernel

theorem ok_root_3_0_5_b5_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_5.r.r.v) T1_4.l.r T2_3.l.l T3_3.r.r T4_0.l.l T5_5.r.r suffix5062 = some suffix5095 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_5.r.r.v) T1_4.l.r T2_3.l.l T3_3.r.r T4_0.l.l T5_5.r.r ([0, 1035, 978673328492524110, 1657647597167875114, 1032412861243364190, 2116699001543566326, 1261850881778590366, 1981590703443064034, 1270620311644050318, 1107, 1207868829405114902, 1999604629473121450, 1225645501474861910, 2431950966349448426, 1504526429607420542, 2251806715050706322, 1468338993676596118, 2027707296552841478, 1244728109890605270, 1883293067092357806, 1262390570189967910, 2270154884705177982, 1469354530103882014, 2089861202820305654, 1451071661778793046, 2405640400783012286, 1478519500687822966, 2171171711007847166, 1442195940063326726, 2603087125536117278, 1703115177525170390, 2350885374613050270, 1639853478941037118] ++ tail) = some tail from by
      intro tail
      rfl) suffix5095
  | decide +kernel

theorem ok_root_3_0_5_b5_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_5.r.l.v) T1_4.l.r T2_3.l.l T3_3.r.r T4_0.l.r T5_5.r.l suffix5095 = some suffix5096 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_5.r.l.v) T1_4.l.r T2_3.l.l T3_3.r.r T4_0.l.r T5_5.r.l ([2621100999732196882] ++ tail) = some tail from by
      intro tail
      rfl) suffix5096
  | decide +kernel

theorem ok_root_3_0_5_b5_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_5.r.r.v) T1_4.l.r T2_3.l.l T3_3.r.r T4_0.l.r T5_5.r.r suffix5096 = some suffix5097 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_5.r.r.v) T1_4.l.r T2_3.l.l T3_3.r.r T4_0.l.r T5_5.r.r ([1909532551261361150] ++ tail) = some tail from by
      intro tail
      rfl) suffix5097
  | decide +kernel

theorem ok_root_3_0_5_b5_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_5.r.l.v) T1_4.l.r T2_3.l.r T3_3.r.l T4_0.l.l T5_5.r.l suffix5097 = some suffix5104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_5.r.l.v) T1_4.l.r T2_3.l.r T3_3.r.l T4_0.l.l T5_5.r.l ([0, 5, 4300943096049817946, 3625403234345924338, 3044438960286463746, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix5104
  | decide +kernel

theorem ok_root_3_0_5_b5_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_5.r.r.v) T1_4.l.r T2_3.l.r T3_3.r.l T4_0.l.l T5_5.r.r suffix5104 = some suffix5124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_5.r.r.v) T1_4.l.r T2_3.l.r T3_3.r.l T4_0.l.l T5_5.r.r ([0, 2262303215041115274, 1235861166576628294, 5, 1163354954866357046, 1107, 1280013791576191326, 2161900774639006906, 1252701793985426150, 5, 3008410644262147226, 1901053271728976382, 5, 1720636453408469798, 5, 2613408081513542430, 1740053192906895638, 5, 1613574145772089918, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix5124
  | decide +kernel

theorem ok_root_3_0_5_b5_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_5.r.l.v) T1_4.l.r T2_3.l.r T3_3.r.l T4_0.l.r T5_5.r.l suffix5124 = some suffix5124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_5.r.l.v) T1_4.l.r T2_3.l.r T3_3.r.l T4_0.l.r T5_5.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5124
  | decide +kernel

theorem ok_root_3_0_5_b5_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_5.r.r.v) T1_4.l.r T2_3.l.r T3_3.r.l T4_0.l.r T5_5.r.r suffix5124 = some suffix5125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_5.r.r.v) T1_4.l.r T2_3.l.r T3_3.r.l T4_0.l.r T5_5.r.r ([1729537893363348570] ++ tail) = some tail from by
      intro tail
      rfl) suffix5125
  | decide +kernel

theorem ok_root_3_0_5_b5_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_5.r.l.v) T1_4.l.r T2_3.l.r T3_3.r.r T4_0.l.l T5_5.r.l suffix5125 = some suffix5126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_5.r.l.v) T1_4.l.r T2_3.l.r T3_3.r.r T4_0.l.l T5_5.r.l ([3310152088473348506] ++ tail) = some tail from by
      intro tail
      rfl) suffix5126
  | decide +kernel

theorem ok_root_3_0_5_b5_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_5.r.r.v) T1_4.l.r T2_3.l.r T3_3.r.r T4_0.l.l T5_5.r.r suffix5126 = some suffix5158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_5.r.r.v) T1_4.l.r T2_3.l.r T3_3.r.r T4_0.l.l T5_5.r.r ([0, 2621101686599808194, 1549474035454824878, 2359892728025052546, 1504323415093932854, 2702166926413317538, 1918540961436177158, 17, 1837475841709315122, 2945360945220892058, 2134713331007107766, 2648123198284215834, 1972583486799197194, 2927346907463050794, 2341879240014644234, 2188756586480039154, 2819611098116780638, 1829312148522659870, 2504121561254982518, 1711963351321358790, 2882310404992037726, 2035818703076626526, 2603087065012139122, 1900587337024975382, 3242597782204183278, 2315331583688568998, 5, 2098903577647903238, 3116497662534505538, 2467979591855706470, 17, 2269820984938222342] ++ tail) = some tail from by
      intro tail
      rfl) suffix5158
  | decide +kernel

theorem ok_root_3_0_5_b5_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_5.r.l.v) T1_4.l.r T2_3.l.r T3_3.r.r T4_0.l.r T5_5.r.l suffix5158 = some suffix5159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_5.r.l.v) T1_4.l.r T2_3.l.r T3_3.r.r T4_0.l.r T5_5.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5159
  | decide +kernel

theorem ok_root_3_0_5_b5_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_5.r.r.v) T1_4.l.r T2_3.l.r T3_3.r.r T4_0.l.r T5_5.r.r suffix5159 = some suffix5160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_5.r.r.v) T1_4.l.r T2_3.l.r T3_3.r.r T4_0.l.r T5_5.r.r ([2125705642151253106] ++ tail) = some tail from by
      intro tail
      rfl) suffix5160
  | decide +kernel

theorem ok_root_3_0_5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_3.r.v).add T4_0.l.v).add T5_5.r.v) T1_4.l T2_3.l T3_3.r T4_0.l T5_5.r suffix4802 = some suffix5160 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_4.l T2_3.l T3_3.r T4_0.l T5_5.r suffix4803 = some suffix5160
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix4971)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4910)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4865)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4863)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4830)
            · exact ok_root_3_0_5_b5_b0
            · exact ok_root_3_0_5_b5_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4864)
            · exact ok_root_3_0_5_b5_b2
            · exact ok_root_3_0_5_b5_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4908)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4879)
            · exact ok_root_3_0_5_b5_b4
            · exact ok_root_3_0_5_b5_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4909)
            · exact ok_root_3_0_5_b5_b6
            · exact ok_root_3_0_5_b5_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4952)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4951)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4920)
            · exact ok_root_3_0_5_b5_b8
            · exact ok_root_3_0_5_b5_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4951)
            · exact ok_root_3_0_5_b5_b10
            · exact ok_root_3_0_5_b5_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4970)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4953)
            · exact ok_root_3_0_5_b5_b12
            · exact ok_root_3_0_5_b5_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4970)
            · exact ok_root_3_0_5_b5_b14
            · exact ok_root_3_0_5_b5_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix5097)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5032)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5030)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4998)
            · exact ok_root_3_0_5_b5_b16
            · exact ok_root_3_0_5_b5_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5031)
            · exact ok_root_3_0_5_b5_b18
            · exact ok_root_3_0_5_b5_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5095)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5062)
            · exact ok_root_3_0_5_b5_b20
            · exact ok_root_3_0_5_b5_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5096)
            · exact ok_root_3_0_5_b5_b22
            · exact ok_root_3_0_5_b5_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5125)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5124)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5104)
            · exact ok_root_3_0_5_b5_b24
            · exact ok_root_3_0_5_b5_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5124)
            · exact ok_root_3_0_5_b5_b26
            · exact ok_root_3_0_5_b5_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5158)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5126)
            · exact ok_root_3_0_5_b5_b28
            · exact ok_root_3_0_5_b5_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5159)
            · exact ok_root_3_0_5_b5_b30
            · exact ok_root_3_0_5_b5_b31

theorem ok_root_3_0_5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_3.r.v).add T4_0.r.v).add T5_5.l.v) T1_4.l T2_3.l T3_3.r T4_0.r T5_5.l suffix5160 = some suffix5160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_3.r.v).add T4_0.r.v).add T5_5.l.v) T1_4.l T2_3.l T3_3.r T4_0.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5160
  | decide +kernel

theorem ok_root_3_0_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_3.r.v).add T4_0.r.v).add T5_5.r.v) T1_4.l T2_3.l T3_3.r T4_0.r T5_5.r suffix5160 = some suffix5161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_3.r.v).add T4_0.r.v).add T5_5.r.v) T1_4.l T2_3.l T3_3.r T4_0.r T5_5.r ([1882510910085822210] ++ tail) = some tail from by
      intro tail
      rfl) suffix5161
  | decide +kernel

theorem ok_root_3_0_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_3.l.v).add T4_0.l.v).add T5_5.l.v) T1_4.l T2_3.r T3_3.l T4_0.l T5_5.l suffix5161 = some suffix5161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_3.l.v).add T4_0.l.v).add T5_5.l.v) T1_4.l T2_3.r T3_3.l T4_0.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5161
  | decide +kernel

theorem ok_root_3_0_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_3.l.v).add T4_0.l.v).add T5_5.r.v) T1_4.l T2_3.r T3_3.l T4_0.l T5_5.r suffix5161 = some suffix5163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_3.l.v).add T4_0.l.v).add T5_5.r.v) T1_4.l T2_3.r T3_3.l T4_0.l T5_5.r ([0, 1369638220643432146] ++ tail) = some tail from by
      intro tail
      rfl) suffix5163
  | decide +kernel

theorem ok_root_3_0_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_3.l.v).add T4_0.r.v).add T5_5.l.v) T1_4.l T2_3.r T3_3.l T4_0.r T5_5.l suffix5163 = some suffix5163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_3.l.v).add T4_0.r.v).add T5_5.l.v) T1_4.l T2_3.r T3_3.l T4_0.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5163
  | decide +kernel

theorem ok_root_3_0_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_3.l.v).add T4_0.r.v).add T5_5.r.v) T1_4.l T2_3.r T3_3.l T4_0.r T5_5.r suffix5163 = some suffix5163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_3.l.v).add T4_0.r.v).add T5_5.r.v) T1_4.l T2_3.r T3_3.l T4_0.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5163
  | decide +kernel

theorem ok_root_3_0_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_3.r.v).add T4_0.l.v).add T5_5.l.v) T1_4.l T2_3.r T3_3.r T4_0.l T5_5.l suffix5163 = some suffix5163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_3.r.v).add T4_0.l.v).add T5_5.l.v) T1_4.l T2_3.r T3_3.r T4_0.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5163
  | decide +kernel

theorem ok_root_3_0_5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_3.r.v).add T4_0.l.v).add T5_5.r.v) T1_4.l T2_3.r T3_3.r T4_0.l T5_5.r suffix5163 = some suffix5170 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_3.r.v).add T4_0.l.v).add T5_5.r.v) T1_4.l T2_3.r T3_3.r T4_0.l T5_5.r ([0, 1999605719149041050, 1873504431848699514, 2377908045107746154, 2396124143981425326, 2630109341028954854, 2350885829325739210] ++ tail) = some tail from by
      intro tail
      rfl) suffix5170
  | decide +kernel

theorem ok_root_3_0_5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_3.r.v).add T4_0.r.v).add T5_5.l.v) T1_4.l T2_3.r T3_3.r T4_0.r T5_5.l suffix5170 = some suffix5170 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_3.r.v).add T4_0.r.v).add T5_5.l.v) T1_4.l T2_3.r T3_3.r T4_0.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5170
  | decide +kernel

theorem ok_root_3_0_5_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_3.r.v).add T4_0.r.v).add T5_5.r.v) T1_4.l T2_3.r T3_3.r T4_0.r T5_5.r suffix5170 = some suffix5170 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_3.r.v).add T4_0.r.v).add T5_5.r.v) T1_4.l T2_3.r T3_3.r T4_0.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5170
  | decide +kernel

theorem ok_root_3_0_5_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_3.l.v).add T4_0.l.v).add T5_5.l.v) T1_4.r T2_3.l T3_3.l T4_0.l T5_5.l suffix5170 = some suffix5170 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_3.l.v).add T4_0.l.v).add T5_5.l.v) T1_4.r T2_3.l T3_3.l T4_0.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5170
  | decide +kernel

theorem ok_root_3_0_5_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_3.l.v).add T4_0.l.v).add T5_5.r.v) T1_4.r T2_3.l T3_3.l T4_0.l T5_5.r suffix5170 = some suffix5171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_3.l.v).add T4_0.l.v).add T5_5.r.v) T1_4.r T2_3.l T3_3.l T4_0.l T5_5.r ([2686485145949959610] ++ tail) = some tail from by
      intro tail
      rfl) suffix5171
  | decide +kernel

theorem ok_root_3_0_5_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_3.l.v).add T4_0.r.v).add T5_5.l.v) T1_4.r T2_3.l T3_3.l T4_0.r T5_5.l suffix5171 = some suffix5171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_3.l.v).add T4_0.r.v).add T5_5.l.v) T1_4.r T2_3.l T3_3.l T4_0.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5171
  | decide +kernel

theorem ok_root_3_0_5_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_3.l.v).add T4_0.r.v).add T5_5.r.v) T1_4.r T2_3.l T3_3.l T4_0.r T5_5.r suffix5171 = some suffix5171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_3.l.v).add T4_0.r.v).add T5_5.r.v) T1_4.r T2_3.l T3_3.l T4_0.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5171
  | decide +kernel

theorem ok_root_3_0_5_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_3.r.v).add T4_0.l.v).add T5_5.l.v) T1_4.r T2_3.l T3_3.r T4_0.l T5_5.l suffix5171 = some suffix5172 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_3.r.v).add T4_0.l.v).add T5_5.l.v) T1_4.r T2_3.l T3_3.r T4_0.l T5_5.l ([4274606547087643938] ++ tail) = some tail from by
      intro tail
      rfl) suffix5172
  | decide +kernel

theorem ok_root_3_0_5_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_3.r.v).add T4_0.l.v).add T5_5.r.v) T1_4.r T2_3.l T3_3.r T4_0.l T5_5.r suffix5172 = some suffix5191 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_3.r.v).add T4_0.l.v).add T5_5.r.v) T1_4.r T2_3.l T3_3.r T4_0.l T5_5.r ([0, 3352199854368240630, 2415574879190380790, 2108771535727620870, 3742733878226317670, 2648993299447959558, 3053445735467865030, 2324276540696556086, 5, 2586316403124465934, 3616396302356525574, 2783741060512059398, 2981388729387250778, 2449964248797794806, 3932720167334703110, 2964856232134414342, 13, 2757070134437720254, 3018644692984786950] ++ tail) = some tail from by
      intro tail
      rfl) suffix5191
  | decide +kernel

theorem ok_root_3_0_5_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_3.r.v).add T4_0.r.v).add T5_5.l.v) T1_4.r T2_3.l T3_3.r T4_0.r T5_5.l suffix5191 = some suffix5191 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_3.r.v).add T4_0.r.v).add T5_5.l.v) T1_4.r T2_3.l T3_3.r T4_0.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5191
  | decide +kernel

theorem ok_root_3_0_5_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_3.r.v).add T4_0.r.v).add T5_5.r.v) T1_4.r T2_3.l T3_3.r T4_0.r T5_5.r suffix5191 = some suffix5192 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_3.r.v).add T4_0.r.v).add T5_5.r.v) T1_4.r T2_3.l T3_3.r T4_0.r T5_5.r ([2576266450955924642] ++ tail) = some tail from by
      intro tail
      rfl) suffix5192
  | decide +kernel

theorem ok_root_3_0_5_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_3.l.v).add T4_0.l.v).add T5_5.l.v) T1_4.r T2_3.r T3_3.l T4_0.l T5_5.l suffix5192 = some suffix5192 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_3.l.v).add T4_0.l.v).add T5_5.l.v) T1_4.r T2_3.r T3_3.l T4_0.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5192
  | decide +kernel


end MUB6Joint.Seed0Native.Slab04_03
