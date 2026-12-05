import MUB6Joint.FirstArithmetic.Parts.Slab09_10.Part000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab09_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_2_9_5_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_9.r.v).add T5_5.l.v) T1_9.r T2_10.r T3_2.r T4_9.r T5_5.l suffix914 = some suffix915 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_9.r.v).add T5_5.l.v) T1_9.r T2_10.r T3_2.r T4_9.r T5_5.l ([1179951571490490490] ++ tail) = some tail from by
      intro tail
      rfl) suffix915
  | decide +kernel

theorem ok_root_2_9_5_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_9.r.v).add T5_5.r.v) T1_9.r T2_10.r T3_2.r T4_9.r T5_5.r suffix915 = some suffix916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_9.r.v).add T5_5.r.v) T1_9.r T2_10.r T3_2.r T4_9.r T5_5.r ([5022112782461162] ++ tail) = some tail from by
      intro tail
      rfl) suffix916
  | decide +kernel

theorem ok_root_2_9_5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_10.v).add T3_2.v).add T4_9.v).add T5_5.v) T1_9 T2_10 T3_2 T4_9 T5_5 suffix52 = some suffix916 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_9 T2_10 T3_2 T4_9 T5_5 suffix53 = some suffix916
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix902)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix204)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix165)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix73)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix68)
            · exact ok_root_2_9_5_b0
            · exact ok_root_2_9_5_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix119)
            · exact ok_root_2_9_5_b2
            · exact ok_root_2_9_5_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix178)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix171)
            · exact ok_root_2_9_5_b4
            · exact ok_root_2_9_5_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix187)
            · exact ok_root_2_9_5_b6
            · exact ok_root_2_9_5_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix470)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix217)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix214)
            · exact ok_root_2_9_5_b8
            · exact ok_root_2_9_5_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix330)
            · exact ok_root_2_9_5_b10
            · exact ok_root_2_9_5_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix480)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix474)
            · exact ok_root_2_9_5_b12
            · exact ok_root_2_9_5_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix576)
            · exact ok_root_2_9_5_b14
            · exact ok_root_2_9_5_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix909)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix905)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix903)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix903)
            · exact ok_root_2_9_5_b16
            · exact ok_root_2_9_5_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix904)
            · exact ok_root_2_9_5_b18
            · exact ok_root_2_9_5_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix907)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix906)
            · exact ok_root_2_9_5_b20
            · exact ok_root_2_9_5_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix908)
            · exact ok_root_2_9_5_b22
            · exact ok_root_2_9_5_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix912)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix910)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix910)
            · exact ok_root_2_9_5_b24
            · exact ok_root_2_9_5_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix911)
            · exact ok_root_2_9_5_b26
            · exact ok_root_2_9_5_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix914)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix913)
            · exact ok_root_2_9_5_b28
            · exact ok_root_2_9_5_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix915)
            · exact ok_root_2_9_5_b30
            · exact ok_root_2_9_5_b31

theorem ok_root_2_9_6 : run_root_2_9 T5_6 suffix916 = some suffix1053 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_6 ([0, 386276198821974926, 1588400577093525510, 0, 5, 5, 5, 5, 5, 5, 5, 0, 7469002875230314, 21, 386186540431130630, 0, 7646170067055054, 0, 403160968495888034, 5, 5, 5, 5, 5, 7469457822832770, 7196036195441042, 7371828938455634, 457803410003981070, 169748526048212386, 1042725402608399546, 5, 21, 5, 5, 5, 5, 6431579583801914, 6423539296417322, 5912876652721906, 5, 340726896348100042, 1488908560920760326, 5, 0, 5, 5, 5, 5, 1, 5, 5, 5, 1984119586886029318, 5, 2262928883680538854, 5, 1, 5, 1, 5, 5, 5, 5, 5, 5, 5, 5, 5, 816728922648473894, 5, 1199103401477010094, 5, 1, 5, 5, 5, 5, 7717088037537138, 0, 21, 7742325340408578, 21, 8231504424216090, 21, 2223, 7984114358868130, 21, 8610234244991170, 8557148449286586, 21, 21, 6713938899806442, 21, 21, 21, 611208805135847430, 0, 1255570842217426950, 296831384457048414, 2223, 935699738366309158, 1, 1, 1, 2335796310000324614, 639510825859654470, 738589854260306814, 207164200683693546, 1, 2426436788180140038, 1760545908551151622, 6855771370541822, 21, 6257353913111414, 6740404237587914, 1, 1, 1739985000414638086, 1132359308189626590, 7515675386062418, 7207692030650122, 21, 1, 988720435894690110, 7410431131316678, 466969547828622318, 6291700871182058, 6424617300176998, 375094916214157942, 5, 21, 6785385471472622, 6310344917234954, 21, 7628328127001890, 5557750960052026, 6063723365021922] ++ tail) = some tail from by
      intro tail
      rfl) suffix1053
  | decide +kernel

theorem ok_root_2_9_7 : run_root_2_9 T5_7 suffix1053 = some suffix1053 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1053
  | decide +kernel

theorem ok_root_2_9_8 : run_root_2_9 T5_8 suffix1053 = some suffix1053 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1053
  | decide +kernel

theorem ok_root_2_9_9 : run_root_2_9 T5_9 suffix1053 = some suffix1053 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1053
  | decide +kernel

theorem ok_root_2_9_10 : run_root_2_9 T5_10 suffix1053 = some suffix1053 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1053
  | decide +kernel

theorem ok_root_2_9_11 : run_root_2_9 T5_11 suffix1053 = some suffix1053 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1053
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix44 = some suffix1053 := by
  have h12 : allH [] run_root_2_9 suffix1053 = some suffix1053 := rfl
  have h11 := prepend (f := run_root_2_9) ok_root_2_9_11 h12
  have h10 := prepend (f := run_root_2_9) ok_root_2_9_10 h11
  have h9 := prepend (f := run_root_2_9) ok_root_2_9_9 h10
  have h8 := prepend (f := run_root_2_9) ok_root_2_9_8 h9
  have h7 := prepend (f := run_root_2_9) ok_root_2_9_7 h8
  have h6 := prepend (f := run_root_2_9) ok_root_2_9_6 h7
  have h5 := prepend (f := run_root_2_9) ok_root_2_9_5 h6
  have h4 := prepend (f := run_root_2_9) ok_root_2_9_4 h5
  have h3 := prepend (f := run_root_2_9) ok_root_2_9_3 h4
  have h2 := prepend (f := run_root_2_9) ok_root_2_9_2 h3
  have h1 := prepend (f := run_root_2_9) ok_root_2_9_1 h2
  have h0 := prepend (f := run_root_2_9) ok_root_2_9_0 h1
  exact h0

noncomputable def run_root_2_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_10.v).add T3_2.v).add T4_10.v).add v.v) T1_9 T2_10 T3_2 T4_10 v

theorem ok_root_2_10_0 : run_root_2_10 T5_0 suffix1053 = some suffix1053 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1053
  | decide +kernel

theorem ok_root_2_10_1 : run_root_2_10 T5_1 suffix1053 = some suffix1053 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1053
  | decide +kernel

theorem ok_root_2_10_2 : run_root_2_10 T5_2 suffix1053 = some suffix1053 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1053
  | decide +kernel

theorem ok_root_2_10_3 : run_root_2_10 T5_3 suffix1053 = some suffix1053 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1053
  | decide +kernel

theorem ok_root_2_10_4 : run_root_2_10 T5_4 suffix1053 = some suffix1055 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_4 ([0, 3464677733580151466] ++ tail) = some tail from by
      intro tail
      rfl) suffix1055
  | decide +kernel

theorem ok_root_2_10_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_10.l.v).add T5_5.l.v) T1_9.l T2_10.l T3_2.l T4_10.l T5_5.l suffix1056 = some suffix1057 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_10.l.v).add T5_5.l.v) T1_9.l T2_10.l T3_2.l T4_10.l T5_5.l ([2828265809781128126] ++ tail) = some tail from by
      intro tail
      rfl) suffix1057
  | decide +kernel

theorem ok_root_2_10_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_10.l.v).add T5_5.r.v) T1_9.l T2_10.l T3_2.l T4_10.l T5_5.r suffix1057 = some suffix1060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_10.l.v).add T5_5.r.v) T1_9.l T2_10.l T3_2.l T4_10.l T5_5.r ([0, 2477626617127021034, 1884158317856659690] ++ tail) = some tail from by
      intro tail
      rfl) suffix1060
  | decide +kernel

theorem ok_root_2_10_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_10.r.v).add T5_5.l.v) T1_9.l T2_10.l T3_2.l T4_10.r T5_5.l suffix1060 = some suffix1060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_10.r.v).add T5_5.l.v) T1_9.l T2_10.l T3_2.l T4_10.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1060
  | decide +kernel

theorem ok_root_2_10_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_10.r.v).add T5_5.r.v) T1_9.l T2_10.l T3_2.l T4_10.r T5_5.r suffix1060 = some suffix1060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_10.r.v).add T5_5.r.v) T1_9.l T2_10.l T3_2.l T4_10.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1060
  | decide +kernel

theorem ok_root_2_10_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_10.l.v).add T5_5.l.v) T1_9.l T2_10.l T3_2.r T4_10.l T5_5.l suffix1060 = some suffix1061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_10.l.v).add T5_5.l.v) T1_9.l T2_10.l T3_2.r T4_10.l T5_5.l ([3107490532253730890] ++ tail) = some tail from by
      intro tail
      rfl) suffix1061
  | decide +kernel

theorem ok_root_2_10_5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_10.l.v).add T5_5.r.v) T1_9.l T2_10.l T3_2.r T4_10.l T5_5.r suffix1061 = some suffix1067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_10.l.v).add T5_5.r.v) T1_9.l T2_10.l T3_2.r T4_10.l T5_5.r ([0, 2981388832692160066, 2423592406378083474, 3233591321787724662, 2981890535876194566, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1067
  | decide +kernel

theorem ok_root_2_10_5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_10.r.v).add T5_5.l.v) T1_9.l T2_10.l T3_2.r T4_10.r T5_5.l suffix1067 = some suffix1067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_10.r.v).add T5_5.l.v) T1_9.l T2_10.l T3_2.r T4_10.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1067
  | decide +kernel

theorem ok_root_2_10_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_10.r.v).add T5_5.r.v) T1_9.l T2_10.l T3_2.r T4_10.r T5_5.r suffix1067 = some suffix1067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_10.r.v).add T5_5.r.v) T1_9.l T2_10.l T3_2.r T4_10.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1067
  | decide +kernel

theorem ok_root_2_10_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_10.l.v).add T5_5.l.v) T1_9.l T2_10.r T3_2.l T4_10.l T5_5.l suffix1067 = some suffix1132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_10.l.v).add T5_5.l.v) T1_9.l T2_10.r T3_2.l T4_10.l T5_5.l ([0, 2847345377206607382, 2199111989555593214, 3305649019455298838, 0, 1981589930531737038, 1648683682591690150, 1936552959343259142, 2513015149872974610, 2296841912778238738, 2485992787638823738, 1585757626967441406, 1149321346967805950, 1, 1540685346802765822, 2260814283888041382, 1810453874894052974, 2485993698011327734, 2215777239609871758, 9, 9, 1103564861424115614, 9, 1, 1675346375338777958, 1233993363050565094, 1648324098962033990, 3089474991441661558, 1, 2037889520401129038, 1, 5, 0, 5, 1123290047596994390, 1, 1, 5, 1649824630996737494, 2243257427774414590, 1820085793633492990, 5, 5, 1, 1, 5, 5, 5, 5, 1, 1, 1, 5, 797769395941154750, 1, 1121517936197509118, 1, 1, 5, 5, 1, 2838144920676835326, 1747403711645543566, 1243309134011440982, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1132
  | decide +kernel

theorem ok_root_2_10_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_10.l.v).add T5_5.r.v) T1_9.l T2_10.r T3_2.l T4_10.l T5_5.r suffix1132 = some suffix1305 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_10.l.v).add T5_5.r.v) T1_9.l T2_10.r T3_2.l T4_10.l T5_5.r ([0, 1263066189942468534, 790742382367968630, 0, 9, 9, 1621722656752086518, 13, 1945639649878223658, 1540798875826133762, 2251804950188018562, 1909768143068486594, 672374617562836990, 213464289717743614, 1140313009489145854, 735450296702136318, 2207, 2207, 1756409300648898214, 1234518744993656518, 9, 9, 9, 9, 9, 9, 9, 9, 1, 1, 833498047997005254, 419562276968648102, 1206970923481935358, 815500339731230222, 0, 9, 1163041418067204866, 1032995580360997586, 1685379809635818258, 13, 6711787963780958, 7001947045957254, 618857928755556094, 33196704172510838, 6720309045525910, 969584545931128270, 880066706841640174, 9, 9, 9, 9, 5626497316793774, 6114439592570110, 410571737892793902, 5638742277635694, 2558304098363371518, 1857031166396927278, 1061021250853740542, 61643852051075070, 1, 1, 0, 601188729356623870, 196189763018776574, 1, 1, 2207, 2207, 2207, 2207, 5, 223748626323775486, 1, 1, 1263588202988445054, 565925887455796982, 1290204897181966142, 754645539362275326, 177226134231556094, 6423247571750742, 1, 1, 239639345114775550, 5948653903552286, 689550174498742270, 248610363524091902, 1, 1, 1, 1, 537866780803079918, 6705641335086950, 618438709620170750, 222455815956176894, 0, 7284508337786734, 7407438703472294, 1, 1, 7143985631342342, 7363561275764246, 366903430165172222, 7028412349067230, 7716220837805982, 1, 1, 7804559582273414, 7830526821076622, 349646530058043390, 7627606913937398, 6686855250095734, 1, 6379258408144390, 6669245767183702, 5903754299518830, 6334496259657334, 21, 1, 6942714726653534, 21, 6608102603460478, 6854083773804190, 0, 1, 1, 1, 1774995740844036094, 1343168540472987646, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 924838983457255422, 754185819285909270, 1, 13, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 752195725833424238, 9, 5258693286109182, 6221246226205974, 1067808364493713406, 194716486074535934] ++ tail) = some tail from by
      intro tail
      rfl) suffix1305
  | decide +kernel

theorem ok_root_2_10_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_10.r.v).add T5_5.l.v) T1_9.l T2_10.r T3_2.l T4_10.r T5_5.l suffix1305 = some suffix1306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_10.r.v).add T5_5.l.v) T1_9.l T2_10.r T3_2.l T4_10.r T5_5.l ([3634621321474703358] ++ tail) = some tail from by
      intro tail
      rfl) suffix1306
  | decide +kernel

theorem ok_root_2_10_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_10.r.v).add T5_5.r.v) T1_9.l T2_10.r T3_2.l T4_10.r T5_5.r suffix1306 = some suffix1309 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_10.r.v).add T5_5.r.v) T1_9.l T2_10.r T3_2.l T4_10.r T5_5.r ([0, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1309
  | decide +kernel

theorem ok_root_2_10_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.r.v).add T4_10.l.v).add T5_5.l.v) T1_9.l T2_10.r T3_2.r T4_10.l T5_5.l suffix1309 = some suffix1357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.r.v).add T4_10.l.v).add T5_5.l.v) T1_9.l T2_10.r T3_2.r T4_10.l T5_5.l ([0, 17, 0, 2837274340006021218, 17, 2846282509779417738, 2487, 17, 2801245680257763962, 17, 3260613718158534426, 17, 1918540755007654682, 17, 17, 3260613743844624034, 3180384703857302314, 0, 5, 2324833016892890090, 2864297221623618806, 2657131419884952934, 5, 3242864409097418978, 3287635629186202026, 5, 5, 5, 2289397749449235622, 5, 2928465243342379770, 5, 1369102558504795638, 1810454595811302694, 2143721728236042922, 17, 5, 5, 1550020384374398518, 5, 2062824352566484206, 3305649344619429334, 3481291151846725682, 3359692977950083650, 17, 1900527168061635578, 17, 2350887173350525274] ++ tail) = some tail from by
      intro tail
      rfl) suffix1357
  | decide +kernel

theorem ok_root_2_10_5_b13_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_9.l.l T2_10.r.l T3_2.r.l T4_10.l.l T5_5.r.l suffix1358 = some suffix1389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_9.l.l T2_10.r.l T3_2.r.l T4_10.l.l T5_5.r.l ([0, 2693158696899012554, 2413934828848576322, 2792237579262339266, 2621100136544508042, 3233591141348549922, 3170540300073956326, 17, 3161532774259037650, 2207, 2207, 2207, 2207, 2227, 2219, 3197562481554171738, 2487, 2008611965955950938, 9, 1972582516152781250, 17, 2305849575546529466, 17, 1549245345305471762, 995346193966132026, 1891518487237561130, 1504208524415544170, 2224785546639624282, 1918540540268750786, 17, 2179748888958314666] ++ tail) = some tail from by
      intro tail
      rfl) suffix1389
  | decide +kernel

theorem ok_root_2_10_5_b13_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_9.l.l T2_10.r.l T3_2.r.l T4_10.l.l T5_5.r.r suffix1389 = some suffix1422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_9.l.l T2_10.r.l T3_2.r.l T4_10.l.l T5_5.r.r ([0, 1964005178944255802, 1613485123615848394, 2306076122472773778, 1991615787952920770, 2882670039767446390, 2451001503863796850, 3017557761140454730, 5, 2219, 2247, 2231, 1370431300635949738, 2219, 2219, 2900323605113951682, 2351851694066759298, 9, 9, 9, 9, 2026626029509383730, 1630449527519442442, 2251805727233824618, 5, 518403948490214186, 5432880191953770, 959342771614747626, 482400478894136366, 1423144220774963034, 698222443784632154, 1855489320869255290, 1324063981035067554] ++ tail) = some tail from by
      intro tail
      rfl) suffix1422
  | decide +kernel

theorem ok_root_2_10_5_b13_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_9.l.l T2_10.r.l T3_2.r.l T4_10.l.r T5_5.r.l suffix1422 = some suffix1423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_9.l.l T2_10.r.l T3_2.r.l T4_10.l.r T5_5.r.l ([3422741350392089234] ++ tail) = some tail from by
      intro tail
      rfl) suffix1423
  | decide +kernel

theorem ok_root_2_10_5_b13_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_9.l.l T2_10.r.l T3_2.r.l T4_10.l.r T5_5.r.r suffix1423 = some suffix1424 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_9.l.l T2_10.r.l T3_2.r.l T4_10.l.r T5_5.r.r ([2440955627027790714] ++ tail) = some tail from by
      intro tail
      rfl) suffix1424
  | decide +kernel

theorem ok_root_2_10_5_b13_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_9.l.l T2_10.r.l T3_2.r.r T4_10.l.l T5_5.r.l suffix1424 = some suffix1439 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_9.l.l T2_10.r.l T3_2.r.r T4_10.l.l T5_5.r.l ([0, 17, 3706469170720387382, 17, 3796542142225597126, 3904628301405319238, 3616397607349945594, 3697462091439100798, 3932221704909197318, 4120800842665537806, 17, 17, 2603087958079390994, 17, 3116498521468855006] ++ tail) = some tail from by
      intro tail
      rfl) suffix1439
  | decide +kernel

theorem ok_root_2_10_5_b13_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_9.l.l T2_10.r.l T3_2.r.r T4_10.l.l T5_5.r.r suffix1439 = some suffix1471 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_9.l.l T2_10.r.l T3_2.r.r T4_10.l.l T5_5.r.r ([0, 3508671031751471270, 5, 3535445969569051302, 5, 1, 5, 3913775224478232710, 5, 3508917923332427782, 2219, 3733490390293017038, 3153378846867190534, 3662453975731752966, 3433091134228377606, 4040043568964603910, 3716285386448695382, 2648123198599107518, 5, 17, 5, 17, 5, 17, 2359893363621352438, 1936554638098543342, 2531029702633772474, 2251806139366520106, 3053448006510989622, 2846414107400146950, 3035433178437555070, 2927346529767060070] ++ tail) = some tail from by
      intro tail
      rfl) suffix1471
  | decide +kernel

theorem ok_root_2_10_5_b13_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_9.l.l T2_10.r.l T3_2.r.r T4_10.l.r T5_5.r.l suffix1471 = some suffix1472 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_9.l.l T2_10.r.l T3_2.r.r T4_10.l.r T5_5.r.l ([3170540986491865034] ++ tail) = some tail from by
      intro tail
      rfl) suffix1472
  | decide +kernel

theorem ok_root_2_10_5_b13_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_9.l.l T2_10.r.l T3_2.r.r T4_10.l.r T5_5.r.r suffix1472 = some suffix1473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_9.l.l T2_10.r.l T3_2.r.r T4_10.l.r T5_5.r.r ([3017418040783074866] ++ tail) = some tail from by
      intro tail
      rfl) suffix1473
  | decide +kernel

theorem ok_root_2_10_5_b13_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_9.l.l T2_10.r.r T3_2.r.l T4_10.l.l T5_5.r.l suffix1473 = some suffix1506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_9.l.l T2_10.r.r T3_2.r.l T4_10.l.l T5_5.r.l ([0, 2207, 2207, 2207, 2207, 2227, 2227, 2227, 2227, 2227, 2215, 2235, 2235, 2407010927321815466, 2227, 2227, 2227, 689146804222393982, 104170922773003830, 1351087202151550390, 635023271331851966, 1765419325378771530, 1148426090848840202, 2107692179556674178, 2487, 951855323990203798, 87375302015065830, 969135137386143574, 311903947491450878, 1460292074912881618, 744391361226193974, 1594397326649073022, 743173102862696102] ++ tail) = some tail from by
      intro tail
      rfl) suffix1506
  | decide +kernel

theorem ok_root_2_10_5_b13_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_9.l.l T2_10.r.r T3_2.r.l T4_10.l.l T5_5.r.r suffix1506 = some suffix1539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_9.l.l T2_10.r.r T3_2.r.l T4_10.l.l T5_5.r.r ([0, 2215, 2247, 2231, 2247, 2219, 2219, 2219, 2219, 2215, 2215, 2215, 2215, 2215, 2215, 2215, 2215, 5825551467728134, 6326473143258182, 50056112961007310, 5780531596234174, 2483, 2483, 2483, 2483, 6696913790107078, 6951527832259838, 6168779106025286, 6599297757457958, 2491, 2491, 2487, 2491] ++ tail) = some tail from by
      intro tail
      rfl) suffix1539
  | decide +kernel

theorem ok_root_2_10_5_b13_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_9.l.l T2_10.r.r T3_2.r.l T4_10.l.r T5_5.r.l suffix1539 = some suffix1570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_9.l.l T2_10.r.r T3_2.r.l T4_10.l.r T5_5.r.l ([0, 3620900132991041090, 2231, 2774223223202819270, 2531028023146024390, 4066757200110627546, 2235, 17, 3170539990084930082, 2235, 2235, 2594290945299288062, 2235, 3350686281138240806, 2235, 3323663562388868182, 2235, 1792439415576653062, 1333071832946855382, 1765417010342554942, 17, 2071662609419184810, 17, 1252184138107617278, 806767107186343934, 1, 1, 2017620440243961046, 1540238678064041350, 17, 1990597936171314374] ++ tail) = some tail from by
      intro tail
      rfl) suffix1570
  | decide +kernel

theorem ok_root_2_10_5_b13_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_9.l.l T2_10.r.r T3_2.r.l T4_10.l.r T5_5.r.r suffix1570 = some suffix1603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_9.l.l T2_10.r.r T3_2.r.l T4_10.l.r T5_5.r.r ([0, 2231, 2231, 2135291170953420238, 1829842442450738374, 2231, 2231, 3035431146624817794, 2594781546472798858, 2231, 2231, 2231, 1217924776193781758, 2231, 2231, 2231, 2231, 607991631901667134, 5001205938995134, 1297042018013138518, 599035950730313726, 1675345421513984754, 1031330022267673538, 2035633004938677018, 1630308415923764170, 338867219508727806, 6088549067624374, 1, 1, 2487, 2491, 2495, 2495] ++ tail) = some tail from by
      intro tail
      rfl) suffix1603
  | decide +kernel

theorem ok_root_2_10_5_b13_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_9.l.l T2_10.r.r T3_2.r.r T4_10.l.l T5_5.r.l suffix1603 = some suffix1629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_9.l.l T2_10.r.r T3_2.r.r T4_10.l.l T5_5.r.l ([0, 3886993504501850974, 2227, 3850585650933638506, 2227, 4391379070263173230, 4004702236791201798, 4562189687664271366, 3154292149387171466, 2227, 3599334873892443986, 2227, 3690308465547674126, 4229961966524449326, 2540038520942618394, 2269822534849308130, 2648124293407131674, 2485994582368773978, 3035434556986835662, 3026426713436792042, 2198636225941248210, 1847557765162940442, 2431952576393681370, 2080733395365624130, 13, 2927392532698039698] ++ tail) = some tail from by
      intro tail
      rfl) suffix1629
  | decide +kernel

theorem ok_root_2_10_5_b13_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_9.l.l T2_10.r.r T3_2.r.r T4_10.l.l T5_5.r.r suffix1629 = some suffix1662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_9.l.l T2_10.r.r T3_2.r.r T4_10.l.l T5_5.r.r ([0, 2219, 2219, 2219, 2219, 3653900380404514822, 3361535466769936390, 4103534420688121862, 3761739754932719622, 2227, 2239, 2227, 2239, 3663682691663773702, 2239, 4266373247205146630, 2239, 2487, 2491, 2487, 2487, 2891319377577050262, 2486443608047587334, 2936354604976096142, 2729188816034812454, 2227, 2239, 2227, 2239, 2388033700536042390, 2239, 2702309308336514066, 2239] ++ tail) = some tail from by
      intro tail
      rfl) suffix1662
  | decide +kernel

theorem ok_root_2_10_5_b13_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_9.l.l T2_10.r.r T3_2.r.r T4_10.l.r T5_5.r.l suffix1662 = some suffix1678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_9.l.l T2_10.r.r T3_2.r.r T4_10.l.r T5_5.r.l ([0, 3652426550087010050, 3742498216167130602, 3607389720556869474, 4174844183853392694, 4021722857126062186, 2235, 3769520303162411314, 3895620757520533682, 4607410676139475790, 4327966733855507834, 2612094873601738818, 2603088528884984338, 2386915643759397322, 2567058997377067538, 2972383741028042498] ++ tail) = some tail from by
      intro tail
      rfl) suffix1678
  | decide +kernel

theorem ok_root_2_10_5_b13_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_9.l.l T2_10.r.r T3_2.r.r T4_10.l.r T5_5.r.r suffix1678 = some suffix1710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_9.l.l T2_10.r.r T3_2.r.r T4_10.l.r T5_5.r.r ([0, 2243, 2243, 3661432357689915090, 3333223236140791506, 4418038237155275054, 3959356646332821902, 4093778522944492550, 3869064296319153110, 2243, 2239, 2243, 2243, 4607806113472971174, 2239, 4607242326190191614, 2243, 2422943414483765202, 2089676621290575778, 17, 2359892203649030298, 2963375687293953378, 2837274631490483338, 2900324631077918234, 2243, 2243, 2243, 2243, 2846282856972846602, 2243, 2918339811027347282, 2243] ++ tail) = some tail from by
      intro tail
      rfl) suffix1710
  | decide +kernel

theorem ok_root_2_10_5_b13_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_9.l.r T2_10.r.l T3_2.r.l T4_10.l.l T5_5.r.l suffix1710 = some suffix1711 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_9.l.r T2_10.r.l T3_2.r.l T4_10.l.l T5_5.r.l ([1639317517872851402] ++ tail) = some tail from by
      intro tail
      rfl) suffix1711
  | decide +kernel

theorem ok_root_2_10_5_b13_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_9.l.r T2_10.r.l T3_2.r.l T4_10.l.l T5_5.r.r suffix1711 = some suffix1712 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_9.l.r T2_10.r.l T3_2.r.l T4_10.l.l T5_5.r.r ([517920893233674634] ++ tail) = some tail from by
      intro tail
      rfl) suffix1712
  | decide +kernel

theorem ok_root_2_10_5_b13_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_9.l.r T2_10.r.l T3_2.r.l T4_10.l.r T5_5.r.l suffix1712 = some suffix1713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_9.l.r T2_10.r.l T3_2.r.l T4_10.l.r T5_5.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1713
  | decide +kernel

theorem ok_root_2_10_5_b13_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_9.l.r T2_10.r.l T3_2.r.l T4_10.l.r T5_5.r.r suffix1713 = some suffix1714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_9.l.r T2_10.r.l T3_2.r.l T4_10.l.r T5_5.r.r ([1504208601180179274] ++ tail) = some tail from by
      intro tail
      rfl) suffix1714
  | decide +kernel

theorem ok_root_2_10_5_b13_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_9.l.r T2_10.r.l T3_2.r.r T4_10.l.l T5_5.r.l suffix1714 = some suffix1715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_9.l.r T2_10.r.l T3_2.r.r T4_10.l.l T5_5.r.l ([2179749790595057490] ++ tail) = some tail from by
      intro tail
      rfl) suffix1715
  | decide +kernel

theorem ok_root_2_10_5_b13_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_9.l.r T2_10.r.l T3_2.r.r T4_10.l.l T5_5.r.r suffix1715 = some suffix1716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_9.l.r T2_10.r.l T3_2.r.r T4_10.l.l T5_5.r.r ([1594281744720401890] ++ tail) = some tail from by
      intro tail
      rfl) suffix1716
  | decide +kernel

theorem ok_root_2_10_5_b13_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_9.l.r T2_10.r.l T3_2.r.r T4_10.l.r T5_5.r.l suffix1716 = some suffix1716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_9.l.r T2_10.r.l T3_2.r.r T4_10.l.r T5_5.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1716
  | decide +kernel

theorem ok_root_2_10_5_b13_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_9.l.r T2_10.r.l T3_2.r.r T4_10.l.r T5_5.r.r suffix1716 = some suffix1717 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_9.l.r T2_10.r.l T3_2.r.r T4_10.l.r T5_5.r.r ([2098684361471633522] ++ tail) = some tail from by
      intro tail
      rfl) suffix1717
  | decide +kernel

theorem ok_root_2_10_5_b13_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_9.l.r T2_10.r.r T3_2.r.l T4_10.l.l T5_5.r.l suffix1717 = some suffix1718 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_9.l.r T2_10.r.r T3_2.r.l T4_10.l.l T5_5.r.l ([860195705897323630] ++ tail) = some tail from by
      intro tail
      rfl) suffix1718
  | decide +kernel

theorem ok_root_2_10_5_b13_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_9.l.r T2_10.r.r T3_2.r.l T4_10.l.l T5_5.r.r suffix1718 = some suffix1719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_9.l.r T2_10.r.r T3_2.r.l T4_10.l.l T5_5.r.r ([5355655840131970] ++ tail) = some tail from by
      intro tail
      rfl) suffix1719
  | decide +kernel

theorem ok_root_2_10_5_b13_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_9.l.r T2_10.r.r T3_2.r.l T4_10.l.r T5_5.r.l suffix1719 = some suffix1720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_9.l.r T2_10.r.r T3_2.r.l T4_10.l.r T5_5.r.l ([1711375154386013438] ++ tail) = some tail from by
      intro tail
      rfl) suffix1720
  | decide +kernel

theorem ok_root_2_10_5_b13_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_9.l.r T2_10.r.r T3_2.r.l T4_10.l.r T5_5.r.r suffix1720 = some suffix1721 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_9.l.r T2_10.r.r T3_2.r.l T4_10.l.r T5_5.r.r ([589978563858910798] ++ tail) = some tail from by
      intro tail
      rfl) suffix1721
  | decide +kernel

theorem ok_root_2_10_5_b13_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_9.l.r T2_10.r.r T3_2.r.r T4_10.l.l T5_5.r.l suffix1721 = some suffix1722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_9.l.r T2_10.r.r T3_2.r.r T4_10.l.l T5_5.r.l ([1801448147727968402] ++ tail) = some tail from by
      intro tail
      rfl) suffix1722
  | decide +kernel

theorem ok_root_2_10_5_b13_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_9.l.r T2_10.r.r T3_2.r.r T4_10.l.l T5_5.r.r suffix1722 = some suffix1753 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_9.l.r T2_10.r.r T3_2.r.r T4_10.l.l T5_5.r.r ([0, 1139418582214846442, 445864111036524450, 1549245645593159858, 1076367487360911514, 1945563018199385386, 1549246199619433538, 2152728158559364730, 1873504861529548250, 302084222231087626, 5400259318385066, 824166934698928802, 4555662992435954, 1414367776597681762, 824519370849166754, 1738397701560600442, 1252008916194617074, 869202441447680354, 319763214129277266, 17, 833173193482668482, 17, 1148425643972364002, 17, 4512052011428682, 5144872157678234, 635015467007494986, 4520255382694802, 364800021992056874, 1324066244019628306, 914238652335565010] ++ tail) = some tail from by
      intro tail
      rfl) suffix1753
  | decide +kernel

theorem ok_root_2_10_5_b13_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_9.l.r T2_10.r.r T3_2.r.r T4_10.l.r T5_5.r.l suffix1753 = some suffix1754 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_9.l.r T2_10.r.r T3_2.r.r T4_10.l.r T5_5.r.l ([2215778612980779546] ++ tail) = some tail from by
      intro tail
      rfl) suffix1754
  | decide +kernel

theorem ok_root_2_10_5_b13_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_9.l.r T2_10.r.r T3_2.r.r T4_10.l.r T5_5.r.r suffix1754 = some suffix1771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_9.l.r T2_10.r.r T3_2.r.r T4_10.l.r T5_5.r.r ([0, 17, 1504209039442970930, 17, 2098684464823494394, 1360094641556261562, 806151698629634834, 17, 1342079547237542674, 2017620332858517578, 1684353840287639538, 1981590960297666714, 17, 17, 617000548807445370, 17, 1306051411727214914] ++ tail) = some tail from by
      intro tail
      rfl) suffix1771
  | decide +kernel

theorem ok_root_2_10_5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.r.v).add T4_10.l.v).add T5_5.r.v) T1_9.l T2_10.r T3_2.r T4_10.l T5_5.r suffix1357 = some suffix1771 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_9.l T2_10.r T3_2.r T4_10.l T5_5.r suffix1358 = some suffix1771
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1710)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1473)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1424)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1422)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1389)
            · exact ok_root_2_10_5_b13_b0
            · exact ok_root_2_10_5_b13_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1423)
            · exact ok_root_2_10_5_b13_b2
            · exact ok_root_2_10_5_b13_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1471)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1439)
            · exact ok_root_2_10_5_b13_b4
            · exact ok_root_2_10_5_b13_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1472)
            · exact ok_root_2_10_5_b13_b6
            · exact ok_root_2_10_5_b13_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1603)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1539)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1506)
            · exact ok_root_2_10_5_b13_b8
            · exact ok_root_2_10_5_b13_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1570)
            · exact ok_root_2_10_5_b13_b10
            · exact ok_root_2_10_5_b13_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1662)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1629)
            · exact ok_root_2_10_5_b13_b12
            · exact ok_root_2_10_5_b13_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1678)
            · exact ok_root_2_10_5_b13_b14
            · exact ok_root_2_10_5_b13_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1717)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1714)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1712)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1711)
            · exact ok_root_2_10_5_b13_b16
            · exact ok_root_2_10_5_b13_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1713)
            · exact ok_root_2_10_5_b13_b18
            · exact ok_root_2_10_5_b13_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1716)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1715)
            · exact ok_root_2_10_5_b13_b20
            · exact ok_root_2_10_5_b13_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1716)
            · exact ok_root_2_10_5_b13_b22
            · exact ok_root_2_10_5_b13_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1721)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1719)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1718)
            · exact ok_root_2_10_5_b13_b24
            · exact ok_root_2_10_5_b13_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1720)
            · exact ok_root_2_10_5_b13_b26
            · exact ok_root_2_10_5_b13_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1753)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1722)
            · exact ok_root_2_10_5_b13_b28
            · exact ok_root_2_10_5_b13_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1754)
            · exact ok_root_2_10_5_b13_b30
            · exact ok_root_2_10_5_b13_b31

theorem ok_root_2_10_5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.r.v).add T4_10.r.v).add T5_5.l.v) T1_9.l T2_10.r T3_2.r T4_10.r T5_5.l suffix1771 = some suffix1772 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.r.v).add T4_10.r.v).add T5_5.l.v) T1_9.l T2_10.r T3_2.r T4_10.r T5_5.l ([3080468985135672258] ++ tail) = some tail from by
      intro tail
      rfl) suffix1772
  | decide +kernel

theorem ok_root_2_10_5_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.r.v).add T4_10.r.v).add T5_5.r.v) T1_9.l T2_10.r T3_2.r T4_10.r T5_5.r suffix1772 = some suffix1816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.r.v).add T4_10.r.v).add T5_5.r.v) T1_9.l T2_10.r T3_2.r T4_10.r T5_5.r ([0, 2936351448133647734, 3080468168714579814, 0, 2450551940752776454, 13, 3134510106414955250, 2792869492554660570, 1, 1, 1, 13, 3143517313638645254, 2586029364541668678, 3251603481399418222, 2802105389690936478, 17, 2008610535305141210, 1, 1, 1972582609899433238, 1486193150236311150, 17, 1, 3233591406264453978, 0, 3571360038741800978, 3360112609083783178, 3796856833776285066, 3814554675654965626, 3490857803772328322, 3706467919660227106, 3463756809402055202, 4255908108950861362, 4103216197435127258, 3931982302585812834, 17, 2540036652247296602, 2296841799982119610, 17, 2864295850961811434, 17, 1549244656983314030, 2116698802443946794] ++ tail) = some tail from by
      intro tail
      rfl) suffix1816
  | decide +kernel

theorem ok_root_2_10_5_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.l.v).add T4_10.l.v).add T5_5.l.v) T1_9.r T2_10.l T3_2.l T4_10.l T5_5.l suffix1816 = some suffix1816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.l.v).add T4_10.l.v).add T5_5.l.v) T1_9.r T2_10.l T3_2.l T4_10.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1816
  | decide +kernel

theorem ok_root_2_10_5_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.l.v).add T4_10.l.v).add T5_5.r.v) T1_9.r T2_10.l T3_2.l T4_10.l T5_5.r suffix1816 = some suffix1816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.l.v).add T4_10.l.v).add T5_5.r.v) T1_9.r T2_10.l T3_2.l T4_10.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1816
  | decide +kernel

theorem ok_root_2_10_5_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.l.v).add T4_10.r.v).add T5_5.l.v) T1_9.r T2_10.l T3_2.l T4_10.r T5_5.l suffix1816 = some suffix1816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.l.v).add T4_10.r.v).add T5_5.l.v) T1_9.r T2_10.l T3_2.l T4_10.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1816
  | decide +kernel


end MUB6Joint.Seed0Native.Slab09_10
