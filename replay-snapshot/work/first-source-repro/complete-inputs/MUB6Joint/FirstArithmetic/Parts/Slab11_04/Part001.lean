import MUB6Joint.FirstArithmetic.Parts.Slab11_04.Part000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab11_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_0_6_5_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_0.r.v).add T4_6.l.v).add T5_5.l.v) T1_11.r T2_4.r T3_0.r T4_6.l T5_5.l suffix967 = some suffix982 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_0.r.v).add T4_6.l.v).add T5_5.l.v) T1_11.r T2_4.r T3_0.r T4_6.l T5_5.l ([0, 4608006720183018658, 4436051674680756130, 4607514224672056770, 4607532469667767354, 4608722854657337074, 21, 4608164319729362978, 21, 21, 21, 4608687850339132578, 4607970535284918130, 4608226055304701418, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix982
  | decide +kernel

theorem ok_root_0_6_5_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_0.r.v).add T4_6.l.v).add T5_5.r.v) T1_11.r T2_4.r T3_0.r T4_6.l T5_5.r suffix982 = some suffix995 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_0.r.v).add T4_6.l.v).add T5_5.r.v) T1_11.r T2_4.r T3_0.r T4_6.l T5_5.r ([0, 21, 4607743163315356818, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix995
  | decide +kernel

theorem ok_root_0_6_5_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_0.r.v).add T4_6.r.v).add T5_5.l.v) T1_11.r T2_4.r T3_0.r T4_6.r T5_5.l suffix995 = some suffix996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_0.r.v).add T4_6.r.v).add T5_5.l.v) T1_11.r T2_4.r T3_0.r T4_6.r T5_5.l ([4608130294729983266] ++ tail) = some tail from by
      intro tail
      rfl) suffix996
  | decide +kernel

theorem ok_root_0_6_5_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_0.r.v).add T4_6.r.v).add T5_5.r.v) T1_11.r T2_4.r T3_0.r T4_6.r T5_5.r suffix996 = some suffix997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_0.r.v).add T4_6.r.v).add T5_5.r.v) T1_11.r T2_4.r T3_0.r T4_6.r T5_5.r ([4607989651747792082] ++ tail) = some tail from by
      intro tail
      rfl) suffix997
  | decide +kernel

theorem ok_root_0_6_5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_4.v).add T3_0.v).add T4_6.v).add T5_5.v) T1_11 T2_4 T3_0 T4_6 T5_5 suffix721 = some suffix997 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_11 T2_4 T3_0 T4_6 T5_5 suffix722 = some suffix997
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix887)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix885)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix725)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix725)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix724)
            · exact ok_root_0_6_5_b0
            · exact ok_root_0_6_5_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix725)
            · exact ok_root_0_6_5_b2
            · exact ok_root_0_6_5_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix883)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix836)
            · exact ok_root_0_6_5_b4
            · exact ok_root_0_6_5_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix884)
            · exact ok_root_0_6_5_b6
            · exact ok_root_0_6_5_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix885)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix885)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix885)
            · exact ok_root_0_6_5_b8
            · exact ok_root_0_6_5_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix885)
            · exact ok_root_0_6_5_b10
            · exact ok_root_0_6_5_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix887)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix886)
            · exact ok_root_0_6_5_b12
            · exact ok_root_0_6_5_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix887)
            · exact ok_root_0_6_5_b14
            · exact ok_root_0_6_5_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix965)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix889)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix889)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix888)
            · exact ok_root_0_6_5_b16
            · exact ok_root_0_6_5_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix889)
            · exact ok_root_0_6_5_b18
            · exact ok_root_0_6_5_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix963)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix940)
            · exact ok_root_0_6_5_b20
            · exact ok_root_0_6_5_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix964)
            · exact ok_root_0_6_5_b22
            · exact ok_root_0_6_5_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix967)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix967)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix966)
            · exact ok_root_0_6_5_b24
            · exact ok_root_0_6_5_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix967)
            · exact ok_root_0_6_5_b26
            · exact ok_root_0_6_5_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix995)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix982)
            · exact ok_root_0_6_5_b28
            · exact ok_root_0_6_5_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix996)
            · exact ok_root_0_6_5_b30
            · exact ok_root_0_6_5_b31

theorem ok_root_0_6_6 : run_root_0_6 T5_6 suffix997 = some suffix1001 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_6 T5_6 ([0, 4175803795091546118, 21, 4608486124130739070] ++ tail) = some tail from by
      intro tail
      rfl) suffix1001
  | decide +kernel

theorem ok_root_0_6_7 : run_root_0_6 T5_7 suffix1001 = some suffix1001 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_6 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1001
  | decide +kernel

theorem ok_root_0_6_8 : run_root_0_6 T5_8 suffix1001 = some suffix1001 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_6 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1001
  | decide +kernel

theorem ok_root_0_6_9 : run_root_0_6 T5_9 suffix1001 = some suffix1001 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_6 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1001
  | decide +kernel

theorem ok_root_0_6_10 : run_root_0_6 T5_10 suffix1001 = some suffix1001 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_6 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1001
  | decide +kernel

theorem ok_root_0_6_11 : run_root_0_6 T5_11 suffix1001 = some suffix1001 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_6 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1001
  | decide +kernel

theorem ok_root_0_6 : run_root_0 T4_6 suffix716 = some suffix1001 := by
  have h12 : allH [] run_root_0_6 suffix1001 = some suffix1001 := rfl
  have h11 := prepend (f := run_root_0_6) ok_root_0_6_11 h12
  have h10 := prepend (f := run_root_0_6) ok_root_0_6_10 h11
  have h9 := prepend (f := run_root_0_6) ok_root_0_6_9 h10
  have h8 := prepend (f := run_root_0_6) ok_root_0_6_8 h9
  have h7 := prepend (f := run_root_0_6) ok_root_0_6_7 h8
  have h6 := prepend (f := run_root_0_6) ok_root_0_6_6 h7
  have h5 := prepend (f := run_root_0_6) ok_root_0_6_5 h6
  have h4 := prepend (f := run_root_0_6) ok_root_0_6_4 h5
  have h3 := prepend (f := run_root_0_6) ok_root_0_6_3 h4
  have h2 := prepend (f := run_root_0_6) ok_root_0_6_2 h3
  have h1 := prepend (f := run_root_0_6) ok_root_0_6_1 h2
  have h0 := prepend (f := run_root_0_6) ok_root_0_6_0 h1
  exact h0

theorem ok_root_0_7 : run_root_0 T4_7 suffix1001 = some suffix1002 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1002
  | decide +kernel

theorem ok_root_0_8 : run_root_0 T4_8 suffix1002 = some suffix1002 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1002
  | decide +kernel

theorem ok_root_0_9 : run_root_0 T4_9 suffix1002 = some suffix1002 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1002
  | decide +kernel

theorem ok_root_0_10 : run_root_0 T4_10 suffix1002 = some suffix1002 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1002
  | decide +kernel

theorem ok_root_0_11 : run_root_0 T4_11 suffix1002 = some suffix1002 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1002
  | decide +kernel

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix1002 := by
  have h12 : allH [] run_root_0 suffix1002 = some suffix1002 := rfl
  have h11 := prepend (f := run_root_0) ok_root_0_11 h12
  have h10 := prepend (f := run_root_0) ok_root_0_10 h11
  have h9 := prepend (f := run_root_0) ok_root_0_9 h10
  have h8 := prepend (f := run_root_0) ok_root_0_8 h9
  have h7 := prepend (f := run_root_0) ok_root_0_7 h8
  have h6 := prepend (f := run_root_0) ok_root_0_6 h7
  have h5 := prepend (f := run_root_0) ok_root_0_5 h6
  have h4 := prepend (f := run_root_0) ok_root_0_4 h5
  have h3 := prepend (f := run_root_0) ok_root_0_3 h4
  have h2 := prepend (f := run_root_0) ok_root_0_2 h3
  have h1 := prepend (f := run_root_0) ok_root_0_1 h2
  have h0 := prepend (f := run_root_0) ok_root_0_0 h1
  exact h0

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_11.v).add T2_4.v).add T3_1.v).add v.v) T1_11 T2_4 T3_1 v L5

theorem ok_root_1_0 : run_root_1 T4_0 suffix1002 = some suffix1002 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1002
  | decide +kernel

theorem ok_root_1_1 : run_root_1 T4_1 suffix1002 = some suffix1002 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1002
  | decide +kernel

theorem ok_root_1_2 : run_root_1 T4_2 suffix1002 = some suffix1002 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1002
  | decide +kernel

theorem ok_root_1_3 : run_root_1 T4_3 suffix1002 = some suffix1002 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1002
  | decide +kernel

theorem ok_root_1_4 : run_root_1 T4_4 suffix1002 = some suffix1002 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1002
  | decide +kernel

theorem ok_root_1_5 : run_root_1 T4_5 suffix1002 = some suffix1145 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_5 ([0, 1810452761434025822, 4201864132860398806, 4472079479319284466, 0, 0, 17, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 4562151556726541210, 3170540359451306970, 0, 17, 17, 17, 4463073863599920634, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 4607847718737631522, 4012712990715210562, 4607839756010522354, 17, 17, 17, 4607602381473036146, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 0, 4147822499761915274, 4607374714140242774, 3895621143673931370, 4607839000226318610, 4607514713057306314, 4607945996094965066, 4535132109805578090, 4436052309162329738, 3634412065191700722, 17, 0, 4608304372985072514, 4463072554438463070, 0, 4085996320486780534, 4608590855151593930, 4608084891293412558, 4608547652217825242, 4607645391149280502, 4608314701521831986, 17, 4608023395885529410, 4526122888556628770, 4607971422615996218, 17, 17, 21, 4609215145877064902, 21, 1, 21, 4077270596334529846, 21, 21, 21, 4607996955915373570, 21, 3931648764198128838, 4607461712812468770, 13, 4165835073832307586, 4607513691534297346, 17, 17, 4608520281316969646, 4608731932507556306, 4608102106557950890, 4608423738967451978, 4607988800128649642, 0, 4608625893846903210, 4608288322335598570, 21, 4607919375568635994, 4607883453472991098, 21, 4607488058414802938, 21, 21, 21, 4608244127038400658, 4607215603036588490, 0, 17, 17, 13, 4608190359378725082, 17, 13, 0, 17, 21, 21, 13, 0, 4608218459869210578] ++ tail) = some tail from by
      intro tail
      rfl) suffix1145
  | decide +kernel

noncomputable def run_root_1_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_4.v).add T3_1.v).add T4_6.v).add v.v) T1_11 T2_4 T3_1 T4_6 v

theorem ok_root_1_6_0 : run_root_1_6 T5_0 suffix1145 = some suffix1145 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1145
  | decide +kernel

theorem ok_root_1_6_1 : run_root_1_6 T5_1 suffix1145 = some suffix1145 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1145
  | decide +kernel

theorem ok_root_1_6_2 : run_root_1_6 T5_2 suffix1145 = some suffix1145 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1145
  | decide +kernel

theorem ok_root_1_6_3 : run_root_1_6 T5_3 suffix1145 = some suffix1145 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1145
  | decide +kernel

theorem ok_root_1_6_4 : run_root_1_6 T5_4 suffix1145 = some suffix1164 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_4 ([0, 0, 17, 17, 17, 17, 17, 2765218252968044682, 17, 17, 17, 3805548645702327226, 4039798442829027794, 3517318500909255394, 3499304716806023682, 4003706342112881066, 3985692819793102858, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1164
  | decide +kernel

theorem ok_root_1_6_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_11.l T2_4.l T3_1.l T4_6.l T5_5.l suffix1165 = some suffix1253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_11.l T2_4.l T3_1.l T4_6.l T5_5.l ([0, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 4327967296941097142, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 2855290202516039266, 3706470797790159710, 17, 17, 17, 3535333917159023770, 17, 17, 17, 17, 17, 2585073022902983726, 0, 17, 4607225000627241854, 3769520797604152286, 4607480701622255958, 17, 17, 17, 4607278339649815126, 17, 17, 17, 17, 17, 17, 17, 17, 2735, 4607928455821550786, 4607287299613058030, 4608087399818527438, 17, 4607699800071898482, 4363995913201599850, 4607867462869279638, 17, 4607339040649176106, 17, 4607515520947323478, 17, 17, 17, 17, 3535333642984621898, 4391017837768795210, 17, 3922642870513051490, 3377707586871461858, 4111794600390313338, 17, 17, 17, 4129808496975905978, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1253
  | decide +kernel

theorem ok_root_1_6_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_11.l T2_4.l T3_1.l T4_6.l T5_5.r suffix1253 = some suffix1282 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_11.l T2_4.l T3_1.l T4_6.l T5_5.r ([0, 4174844849212334894, 4607375483052466350, 4373003928676663382, 1, 3958672101164803178, 4544140524536336862, 4147823835328766486, 4427346293713428510, 17, 4075765700779188782, 17, 17, 4607427615524291722, 4607832407228908326, 4607524956822200958, 4607885707953201454, 4526125567839970658, 4607586365304759294, 4607252440744887142, 4607657146583704110, 4373002618795525314, 4607304448923665166, 4481089529585255142, 4607375277338239302, 17, 4481089443015255058, 4282931137156260874, 4580169064406303294] ++ tail) = some tail from by
      intro tail
      rfl) suffix1282
  | decide +kernel

theorem ok_root_1_6_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_11.l T2_4.l T3_1.l T4_6.r T5_5.l suffix1282 = some suffix1293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_11.l T2_4.l T3_1.l T4_6.r T5_5.l ([0, 13, 13, 13, 4039737557222593666, 13, 13, 13, 4391017734949880510, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1293
  | decide +kernel

theorem ok_root_1_6_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_11.l T2_4.l T3_1.l T4_6.r T5_5.r suffix1293 = some suffix1294 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_11.l T2_4.l T3_1.l T4_6.r T5_5.r ([4255910295423304334] ++ tail) = some tail from by
      intro tail
      rfl) suffix1294
  | decide +kernel

theorem ok_root_1_6_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_11.l T2_4.l T3_1.r T4_6.l T5_5.l suffix1294 = some suffix1303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_11.l T2_4.l T3_1.r T4_6.l T5_5.l ([0, 17, 17, 17, 17, 17, 17, 4003708148910523954, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1303
  | decide +kernel

theorem ok_root_1_6_5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_11.l T2_4.l T3_1.r T4_6.l T5_5.r suffix1303 = some suffix1310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_11.l T2_4.l T3_1.r T4_6.l T5_5.r ([0, 17, 4039737349505909574, 4363996049697424946, 4526126057298437210, 4607542822792061734, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1310
  | decide +kernel

theorem ok_root_1_6_5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_11.l T2_4.l T3_1.r T4_6.r T5_5.l suffix1310 = some suffix1311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_11.l T2_4.l T3_1.r T4_6.r T5_5.l ([3670441828653598162] ++ tail) = some tail from by
      intro tail
      rfl) suffix1311
  | decide +kernel

theorem ok_root_1_6_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_11.l T2_4.l T3_1.r T4_6.r T5_5.r suffix1311 = some suffix1312 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_11.l T2_4.l T3_1.r T4_6.r T5_5.r ([4210874195751838574] ++ tail) = some tail from by
      intro tail
      rfl) suffix1312
  | decide +kernel

theorem ok_root_1_6_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_11.l T2_4.r T3_1.l T4_6.l T5_5.l suffix1312 = some suffix1313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_11.l T2_4.r T3_1.l T4_6.l T5_5.l ([3922642321537214226] ++ tail) = some tail from by
      intro tail
      rfl) suffix1313
  | decide +kernel

theorem ok_root_1_6_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_11.l T2_4.r T3_1.l T4_6.l T5_5.r suffix1313 = some suffix1314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_11.l T2_4.r T3_1.l T4_6.l T5_5.r ([3877606634417292890] ++ tail) = some tail from by
      intro tail
      rfl) suffix1314
  | decide +kernel

theorem ok_root_1_6_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_11.l T2_4.r T3_1.l T4_6.r T5_5.l suffix1314 = some suffix1315 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_11.l T2_4.r T3_1.l T4_6.r T5_5.l ([3967678816001951050] ++ tail) = some tail from by
      intro tail
      rfl) suffix1315
  | decide +kernel

theorem ok_root_1_6_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_11.l T2_4.r T3_1.l T4_6.r T5_5.r suffix1315 = some suffix1316 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_11.l T2_4.r T3_1.l T4_6.r T5_5.r ([4030729472660792370] ++ tail) = some tail from by
      intro tail
      rfl) suffix1316
  | decide +kernel

theorem ok_root_1_6_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_11.l T2_4.r T3_1.r T4_6.l T5_5.l suffix1316 = some suffix1317 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_11.l T2_4.r T3_1.r T4_6.l T5_5.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1317
  | decide +kernel

theorem ok_root_1_6_5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_11.l T2_4.r T3_1.r T4_6.l T5_5.r suffix1317 = some suffix1318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_11.l T2_4.r T3_1.r T4_6.l T5_5.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1318
  | decide +kernel

theorem ok_root_1_6_5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_11.l T2_4.r T3_1.r T4_6.r T5_5.l suffix1318 = some suffix1319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_11.l T2_4.r T3_1.r T4_6.r T5_5.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1319
  | decide +kernel

theorem ok_root_1_6_5_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_11.l T2_4.r T3_1.r T4_6.r T5_5.r suffix1319 = some suffix1320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_11.l T2_4.r T3_1.r T4_6.r T5_5.r ([3967679103462974594] ++ tail) = some tail from by
      intro tail
      rfl) suffix1320
  | decide +kernel

theorem ok_root_1_6_5_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_11.r T2_4.l T3_1.l T4_6.l T5_5.l suffix1320 = some suffix1384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_11.r T2_4.l T3_1.l T4_6.l T5_5.l ([0, 4418038057199991602, 0, 4608200610827299090, 21, 4608390766410180034, 21, 4607787297111411090, 4608337318987056738, 4608016889113364106, 4608425812669080746, 4607276884133570474, 21, 4607550516583408818, 21, 17, 4607787460480222666, 17, 4607893537712243746, 21, 21, 21, 21, 4608794217498135074, 21, 4608856606452705162, 21, 21, 21, 21, 21, 4608024379465640234, 21, 21, 21, 4607304600125962298, 4607867420526634450, 3985692827418577594, 4607409718114183218, 4255909505215539354, 4607524587211327074, 4138814554062555458, 4607373890382071570, 4327966502882420522, 4607436098746852690, 17, 4409031071990392738, 17, 4526125177748211202, 4608371894642277058, 4608565648695928930, 4608522269702063858, 4607875344313379570, 4608227359434999986, 4607972737201109250, 4608227840680748874, 4607918526812309946, 4608217902734976962, 4607936952263616466, 21, 4607408756716546578, 4607848801475053618, 4607506192428181562, 4607840529485235906] ++ tail) = some tail from by
      intro tail
      rfl) suffix1384
  | decide +kernel

theorem ok_root_1_6_5_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_11.r T2_4.l T3_1.l T4_6.l T5_5.r suffix1384 = some suffix1416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_11.r T2_4.l T3_1.l T4_6.l T5_5.r ([0, 4608130817424647714, 21, 4608113788055209090, 21, 4607823271556318898, 4608087364439860634, 4607850102434866474, 4608070176223798298, 4607699560220124602, 21, 4607682517890352178, 21, 4607374387910805074, 4607638493725320514, 4607418815178147034, 21, 21, 21, 21, 21, 4608407859395299226, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1416
  | decide +kernel

theorem ok_root_1_6_5_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_11.r T2_4.l T3_1.l T4_6.r T5_5.l suffix1416 = some suffix1428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_11.r T2_4.l T3_1.l T4_6.r T5_5.l ([0, 4608034950188459066, 4607278829877966410, 13, 4607260628343825682, 4607612411516199902, 17, 4607322268993782898, 4608307319272588802, 21, 4607700153243272858, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1428
  | decide +kernel

theorem ok_root_1_6_5_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_11.r T2_4.l T3_1.l T4_6.r T5_5.r suffix1428 = some suffix1439 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_11.r T2_4.l T3_1.l T4_6.r T5_5.r ([0, 13, 13, 13, 4607788419016221406, 4607551044470317958, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1439
  | decide +kernel

theorem ok_root_1_6_5_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_11.r T2_4.l T3_1.r T4_6.l T5_5.l suffix1439 = some suffix1450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_11.r T2_4.l T3_1.r T4_6.l T5_5.l ([0, 4589175683147999346, 17, 4607322388342851282, 17, 17, 17, 4608025693372852098, 4607567652567959650, 17, 4607612019726714650] ++ tail) = some tail from by
      intro tail
      rfl) suffix1450
  | decide +kernel

theorem ok_root_1_6_5_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_11.r T2_4.l T3_1.r T4_6.l T5_5.r suffix1450 = some suffix1451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_11.r T2_4.l T3_1.r T4_6.l T5_5.r ([4607348420282181570] ++ tail) = some tail from by
      intro tail
      rfl) suffix1451
  | decide +kernel

theorem ok_root_1_6_5_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_11.r T2_4.l T3_1.r T4_6.r T5_5.l suffix1451 = some suffix1460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_11.r T2_4.l T3_1.r T4_6.r T5_5.l ([0, 13, 13, 17, 17, 17, 4608131482955335250, 17, 4607735440057722338] ++ tail) = some tail from by
      intro tail
      rfl) suffix1460
  | decide +kernel

theorem ok_root_1_6_5_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_11.r T2_4.l T3_1.r T4_6.r T5_5.r suffix1460 = some suffix1461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_11.r T2_4.l T3_1.r T4_6.r T5_5.r ([4607507072234145298] ++ tail) = some tail from by
      intro tail
      rfl) suffix1461
  | decide +kernel

theorem ok_root_1_6_5_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_11.r T2_4.r T3_1.l T4_6.l T5_5.l suffix1461 = some suffix1486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_11.r T2_4.r T3_1.l T4_6.l T5_5.l ([0, 17, 17, 17, 17, 17, 17, 17, 17, 4607583983488641282, 21, 21, 21, 17, 17, 17, 21, 17, 4607760008227456746, 17, 21, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1486
  | decide +kernel

theorem ok_root_1_6_5_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_11.r T2_4.r T3_1.l T4_6.l T5_5.r suffix1486 = some suffix1506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_11.r T2_4.r T3_1.l T4_6.l T5_5.r ([0, 4607347536471532922, 21, 4607339281577788422, 21, 17, 17, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 17, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1506
  | decide +kernel

theorem ok_root_1_6_5_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_11.r T2_4.r T3_1.l T4_6.r T5_5.l suffix1506 = some suffix1507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_11.r T2_4.r T3_1.l T4_6.r T5_5.l ([4607435815446742498] ++ tail) = some tail from by
      intro tail
      rfl) suffix1507
  | decide +kernel

theorem ok_root_1_6_5_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_11.r T2_4.r T3_1.l T4_6.r T5_5.r suffix1507 = some suffix1508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_11.r T2_4.r T3_1.l T4_6.r T5_5.r ([4607330451216835986] ++ tail) = some tail from by
      intro tail
      rfl) suffix1508
  | decide +kernel

theorem ok_root_1_6_5_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_11.r T2_4.r T3_1.r T4_6.l T5_5.l suffix1508 = some suffix1509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_11.r T2_4.r T3_1.r T4_6.l T5_5.l ([4336973254907627546] ++ tail) = some tail from by
      intro tail
      rfl) suffix1509
  | decide +kernel

theorem ok_root_1_6_5_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_11.r T2_4.r T3_1.r T4_6.l T5_5.r suffix1509 = some suffix1510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_11.r T2_4.r T3_1.r T4_6.l T5_5.r ([4363995093089306538] ++ tail) = some tail from by
      intro tail
      rfl) suffix1510
  | decide +kernel

theorem ok_root_1_6_5_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_11.r T2_4.r T3_1.r T4_6.r T5_5.l suffix1510 = some suffix1511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_11.r T2_4.r T3_1.r T4_6.r T5_5.l ([4373002532946060962] ++ tail) = some tail from by
      intro tail
      rfl) suffix1511
  | decide +kernel

theorem ok_root_1_6_5_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_11.r T2_4.r T3_1.r T4_6.r T5_5.r suffix1511 = some suffix1512 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_11.r T2_4.r T3_1.r T4_6.r T5_5.r ([4490096320683591170] ++ tail) = some tail from by
      intro tail
      rfl) suffix1512
  | decide +kernel

theorem ok_root_1_6_5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_4.v).add T3_1.v).add T4_6.v).add T5_5.v) T1_11 T2_4 T3_1 T4_6 T5_5 suffix1164 = some suffix1512 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_11 T2_4 T3_1 T4_6 T5_5 suffix1165 = some suffix1512
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1320)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1312)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1294)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1282)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1253)
            · exact ok_root_1_6_5_b0
            · exact ok_root_1_6_5_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1293)
            · exact ok_root_1_6_5_b2
            · exact ok_root_1_6_5_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1310)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1303)
            · exact ok_root_1_6_5_b4
            · exact ok_root_1_6_5_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1311)
            · exact ok_root_1_6_5_b6
            · exact ok_root_1_6_5_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1316)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1314)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1313)
            · exact ok_root_1_6_5_b8
            · exact ok_root_1_6_5_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1315)
            · exact ok_root_1_6_5_b10
            · exact ok_root_1_6_5_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1318)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1317)
            · exact ok_root_1_6_5_b12
            · exact ok_root_1_6_5_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1319)
            · exact ok_root_1_6_5_b14
            · exact ok_root_1_6_5_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1461)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1439)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1416)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1384)
            · exact ok_root_1_6_5_b16
            · exact ok_root_1_6_5_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1428)
            · exact ok_root_1_6_5_b18
            · exact ok_root_1_6_5_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1451)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1450)
            · exact ok_root_1_6_5_b20
            · exact ok_root_1_6_5_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1460)
            · exact ok_root_1_6_5_b22
            · exact ok_root_1_6_5_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1508)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1506)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1486)
            · exact ok_root_1_6_5_b24
            · exact ok_root_1_6_5_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1507)
            · exact ok_root_1_6_5_b26
            · exact ok_root_1_6_5_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1510)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1509)
            · exact ok_root_1_6_5_b28
            · exact ok_root_1_6_5_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1511)
            · exact ok_root_1_6_5_b30
            · exact ok_root_1_6_5_b31

theorem ok_root_1_6_6 : run_root_1_6 T5_6 suffix1512 = some suffix1524 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_6 ([0, 4003928763991179942, 1, 4174933608012432294, 4040247832063074742, 4607489874661074338, 4607516658412471214, 4607410803835201186, 4607490166668526786, 4472081793417414146, 4436053541892785226, 4291938396481512754] ++ tail) = some tail from by
      intro tail
      rfl) suffix1524
  | decide +kernel

theorem ok_root_1_6_7 : run_root_1_6 T5_7 suffix1524 = some suffix1524 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1524
  | decide +kernel

theorem ok_root_1_6_8 : run_root_1_6 T5_8 suffix1524 = some suffix1524 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1524
  | decide +kernel

theorem ok_root_1_6_9 : run_root_1_6 T5_9 suffix1524 = some suffix1524 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1524
  | decide +kernel

theorem ok_root_1_6_10 : run_root_1_6 T5_10 suffix1524 = some suffix1524 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1524
  | decide +kernel

theorem ok_root_1_6_11 : run_root_1_6 T5_11 suffix1524 = some suffix1524 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1524
  | decide +kernel

theorem ok_root_1_6 : run_root_1 T4_6 suffix1145 = some suffix1524 := by
  have h12 : allH [] run_root_1_6 suffix1524 = some suffix1524 := rfl
  have h11 := prepend (f := run_root_1_6) ok_root_1_6_11 h12
  have h10 := prepend (f := run_root_1_6) ok_root_1_6_10 h11
  have h9 := prepend (f := run_root_1_6) ok_root_1_6_9 h10
  have h8 := prepend (f := run_root_1_6) ok_root_1_6_8 h9
  have h7 := prepend (f := run_root_1_6) ok_root_1_6_7 h8
  have h6 := prepend (f := run_root_1_6) ok_root_1_6_6 h7
  have h5 := prepend (f := run_root_1_6) ok_root_1_6_5 h6
  have h4 := prepend (f := run_root_1_6) ok_root_1_6_4 h5
  have h3 := prepend (f := run_root_1_6) ok_root_1_6_3 h4
  have h2 := prepend (f := run_root_1_6) ok_root_1_6_2 h3
  have h1 := prepend (f := run_root_1_6) ok_root_1_6_1 h2
  have h0 := prepend (f := run_root_1_6) ok_root_1_6_0 h1
  exact h0

theorem ok_root_1_7 : run_root_1 T4_7 suffix1524 = some suffix1533 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_7 ([3134514101414729498, 0, 13, 13, 4607700904694727850, 13, 4598183111381926986, 4607348640126657494, 3734425227462352902] ++ tail) = some tail from by
      intro tail
      rfl) suffix1533
  | decide +kernel

theorem ok_root_1_8 : run_root_1 T4_8 suffix1533 = some suffix1534 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_8 ([3262290580688638110] ++ tail) = some tail from by
      intro tail
      rfl) suffix1534
  | decide +kernel

theorem ok_root_1_9 : run_root_1 T4_9 suffix1534 = some suffix1534 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1534
  | decide +kernel

theorem ok_root_1_10 : run_root_1 T4_10 suffix1534 = some suffix1534 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1534
  | decide +kernel

theorem ok_root_1_11 : run_root_1 T4_11 suffix1534 = some suffix1534 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1534
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix1002 = some suffix1534 := by
  have h12 : allH [] run_root_1 suffix1534 = some suffix1534 := rfl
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

theorem ok_root_2 : run_root T3_2 suffix1534 = some suffix1553 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([1060988541391219862, 564721069528428542, 1335135423427448294, 0, 0, 3580369672646051482, 4273924426957407290, 4571161478297642858, 4607559771084719746, 17, 4418038752147220082, 0, 0, 0, 4607304625008444490, 4607701350802251782, 3510559576154763270, 2407344652771559834, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1553
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix1553 = some suffix1564 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 0, 0, 0, 7005011165113766, 6626302709427726, 7216485796064966, 0, 0, 0, 2110063062540020698] ++ tail) = some tail from by
      intro tail
      rfl) suffix1564
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix1564 = some suffix1585 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 620634048566971710, 0, 0, 21, 7638273612828022, 7268245608951110, 0, 0, 0, 268914162798902558, 311474059864923934, 13, 2631527157714913802, 0, 0, 2855288120510048402, 0, 0, 2972382878276961874, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1585
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix1585 = some suffix1603 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([175638193378556186, 0, 8185837755885786, 2786039326924622226, 5974380097223482, 907660050685868714, 2839070972229741098, 0, 5806486285061622, 2830098957188196554, 3526323748080609578, 0, 2522152809372404490, 2305997963041696722, 9, 0, 3377706501381719634, 3188555145275148410] ++ tail) = some tail from by
      intro tail
      rfl) suffix1603
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix1603 = some suffix1604 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1604
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix1604 = some suffix1604 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1604
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix1604 = some suffix1606 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([1578806338329792542, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1606
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix1606 = some suffix1611 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 0, 509469707390200274, 0, 1790321588005946038] ++ tail) = some tail from by
      intro tail
      rfl) suffix1611
  | decide +kernel

noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_11.v).add T2_4.v).add T3_10.v).add v.v) T1_11 T2_4 T3_10 v L5

theorem ok_root_10_0 : run_root_10 T4_0 suffix1611 = some suffix1611 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1611
  | decide +kernel

theorem ok_root_10_1 : run_root_10 T4_1 suffix1611 = some suffix1611 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1611
  | decide +kernel

theorem ok_root_10_2 : run_root_10 T4_2 suffix1611 = some suffix1616 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_2 ([21, 0, 4564931296496618, 4555920103189638, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1616
  | decide +kernel

noncomputable def run_root_10_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_4.v).add T3_10.v).add T4_3.v).add v.v) T1_11 T2_4 T3_10 T4_3 v

theorem ok_root_10_3_0 : run_root_10_3 T5_0 suffix1616 = some suffix1616 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1616
  | decide +kernel

theorem ok_root_10_3_1 : run_root_10_3 T5_1 suffix1616 = some suffix1616 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1616
  | decide +kernel


end MUB6Joint.Seed0Native.Slab11_04
