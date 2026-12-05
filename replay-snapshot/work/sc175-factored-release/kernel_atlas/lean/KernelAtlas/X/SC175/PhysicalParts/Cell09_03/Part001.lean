import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell09_03.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_0_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_3.v).add T3_8.v).add T4_0.v).add T5_1.v) T1_9 T2_3 T3_8 T4_0 T5_1 suffix604 = some suffix1033 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_3 T3_8 T4_0 T5_1 suffix605 = some suffix1033
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1020)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix622)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix607)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix607)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix606)
            · exact ok_root_8_0_1_b0
            · exact ok_root_8_0_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix607)
            · exact ok_root_8_0_1_b2
            · exact ok_root_8_0_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix620)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix619)
            · exact ok_root_8_0_1_b4
            · exact ok_root_8_0_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix621)
            · exact ok_root_8_0_1_b6
            · exact ok_root_8_0_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix636)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix635)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix634)
            · exact ok_root_8_0_1_b8
            · exact ok_root_8_0_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix636)
            · exact ok_root_8_0_1_b10
            · exact ok_root_8_0_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1002)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix986)
            · exact ok_root_8_0_1_b12
            · exact ok_root_8_0_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1016)
            · exact ok_root_8_0_1_b14
            · exact ok_root_8_0_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1021)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1020)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1020)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1020)
            · exact ok_root_8_0_1_b16
            · exact ok_root_8_0_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1020)
            · exact ok_root_8_0_1_b18
            · exact ok_root_8_0_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1021)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1021)
            · exact ok_root_8_0_1_b20
            · exact ok_root_8_0_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1021)
            · exact ok_root_8_0_1_b22
            · exact ok_root_8_0_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1022)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1022)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1022)
            · exact ok_root_8_0_1_b24
            · exact ok_root_8_0_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1022)
            · exact ok_root_8_0_1_b26
            · exact ok_root_8_0_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1031)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1030)
            · exact ok_root_8_0_1_b28
            · exact ok_root_8_0_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1032)
            · exact ok_root_8_0_1_b30
            · exact ok_root_8_0_1_b31

theorem ok_root_8_0_2 : run_root_8_0 T5_2 suffix1033 = some suffix1035 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_2 ([0, 2777420277892740618] ++ tail) = some tail from by
      intro tail
      rfl) suffix1035
  | decide +kernel

theorem ok_root_8_0_3 : run_root_8_0 T5_3 suffix1035 = some suffix1035 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1035
  | decide +kernel

theorem ok_root_8_0_4 : run_root_8_0 T5_4 suffix1035 = some suffix1035 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1035
  | decide +kernel

theorem ok_root_8_0_5 : run_root_8_0 T5_5 suffix1035 = some suffix1035 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1035
  | decide +kernel

theorem ok_root_8_0_6 : run_root_8_0 T5_6 suffix1035 = some suffix1035 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1035
  | decide +kernel

theorem ok_root_8_0_7 : run_root_8_0 T5_7 suffix1035 = some suffix1035 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1035
  | decide +kernel

theorem ok_root_8_0_8 : run_root_8_0 T5_8 suffix1035 = some suffix1035 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1035
  | decide +kernel

theorem ok_root_8_0_9 : run_root_8_0 T5_9 suffix1035 = some suffix1035 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1035
  | decide +kernel

theorem ok_root_8_0_10 : run_root_8_0 T5_10 suffix1035 = some suffix1035 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1035
  | decide +kernel

theorem ok_root_8_0_11 : run_root_8_0 T5_11 suffix1035 = some suffix1036 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_11 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1036
  | decide +kernel

theorem ok_root_8_0 : run_root_8 T4_0 suffix453 = some suffix1036 := by
  have h12 : allH [] run_root_8_0 suffix1036 = some suffix1036 := rfl
  have h11 := prepend (f := run_root_8_0) ok_root_8_0_11 h12
  have h10 := prepend (f := run_root_8_0) ok_root_8_0_10 h11
  have h9 := prepend (f := run_root_8_0) ok_root_8_0_9 h10
  have h8 := prepend (f := run_root_8_0) ok_root_8_0_8 h9
  have h7 := prepend (f := run_root_8_0) ok_root_8_0_7 h8
  have h6 := prepend (f := run_root_8_0) ok_root_8_0_6 h7
  have h5 := prepend (f := run_root_8_0) ok_root_8_0_5 h6
  have h4 := prepend (f := run_root_8_0) ok_root_8_0_4 h5
  have h3 := prepend (f := run_root_8_0) ok_root_8_0_3 h4
  have h2 := prepend (f := run_root_8_0) ok_root_8_0_2 h3
  have h1 := prepend (f := run_root_8_0) ok_root_8_0_1 h2
  have h0 := prepend (f := run_root_8_0) ok_root_8_0_0 h1
  exact h0

theorem ok_root_8_1 : run_root_8 T4_1 suffix1036 = some suffix1039 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1039
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix1039 = some suffix1039 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1039
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix1039 = some suffix1039 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1039
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix1039 = some suffix1039 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1039
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix1039 = some suffix1040 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([3547687718586941958] ++ tail) = some tail from by
      intro tail
      rfl) suffix1040
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix1040 = some suffix1041 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([2966484922957178586] ++ tail) = some tail from by
      intro tail
      rfl) suffix1041
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix1041 = some suffix1043 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([1372829835847529278, 701934709445227778] ++ tail) = some tail from by
      intro tail
      rfl) suffix1043
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix1043 = some suffix1046 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([422419179799280018, 8662761579884822, 7865006502140194] ++ tail) = some tail from by
      intro tail
      rfl) suffix1046
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix1046 = some suffix1048 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([7495137466120666, 7337705036929490] ++ tail) = some tail from by
      intro tail
      rfl) suffix1048
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix1048 = some suffix1080 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([0, 0, 5442173989792338, 21, 6708227687897622, 21, 7635994660411666, 0, 5, 599956546092267682, 7453125887441538, 7957854358485514, 5, 5, 5, 5, 0, 1426633937017365914, 8660027068922210, 5, 927332511686301226, 7364530496944794, 7855837157612154, 6360686204508914, 1052074305999694306, 0, 539095610567862490, 1849598468229121778, 0, 6380227181066794, 726727313902795010, 6960699607284466] ++ tail) = some tail from by
      intro tail
      rfl) suffix1080
  | decide +kernel

noncomputable def run_root_8_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_3.v).add T3_8.v).add T4_11.v).add v.v) T1_9 T2_3 T3_8 T4_11 v

theorem ok_root_8_11_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_3.l T3_8.l T4_11.l T5_0.l suffix1081 = some suffix1088 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_3.l T3_8.l T4_11.l T5_0.l ([0, 887622539724909538, 148625646391929578, 1148425351528499766, 6548094916078862, 5447172706110710, 153130048397237750] ++ tail) = some tail from by
      intro tail
      rfl) suffix1088
  | decide +kernel

theorem ok_root_8_11_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_3.l T3_8.l T4_11.l T5_0.r suffix1088 = some suffix1178 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_3.l T3_8.l T4_11.l T5_0.r ([0, 997390993534098510, 9, 2135681021729840130, 9, 654828198051192542, 1042682187981266198, 0, 975, 975, 975, 975, 9, 0, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 0, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 6049211785771846, 647450196561726242, 0, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 87, 975, 975, 975, 975, 975, 975, 975, 975, 0, 975, 975, 975, 975, 975, 9, 975, 975, 975, 975, 975, 975, 87, 975, 975, 975, 975, 975, 975, 975, 2838101216528054946, 9, 1703911043316587838, 1983775510605503354] ++ tail) = some tail from by
      intro tail
      rfl) suffix1178
  | decide +kernel

theorem ok_root_8_11_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_3.l T3_8.l T4_11.r T5_0.l suffix1178 = some suffix1182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_3.l T3_8.l T4_11.r T5_0.l ([0, 17, 2305851528408104174, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1182
  | decide +kernel

theorem ok_root_8_11_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.r.v) T1_9.l T2_3.l T3_8.l T4_11.r T5_0.r suffix1182 = some suffix1246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.r.v) T1_9.l T2_3.l T3_8.l T4_11.r T5_0.r ([0, 2846564131094403994, 2739198384270219970, 1928498408620825950, 1947132231969414206, 2495995645882538994, 3323664113456372154, 3396319052292020466, 17, 3634412350590835058, 0, 975, 975, 975, 975, 975, 2297283902269562462, 2315763897103031654, 975, 87, 975, 87, 87, 87, 87, 87, 975, 975, 975, 975, 975, 975, 87, 0, 975, 9, 2856212886735297418, 9, 975, 1983670403763018838, 2325144406648167590, 2352490996291345422, 87, 975, 87, 87, 87, 87, 87, 87, 975, 975, 975, 975, 87, 975, 87, 87, 3017419763506035642, 2999950134927694618, 9, 2630901041381514278, 2622539676661062450, 3009335145342704402] ++ tail) = some tail from by
      intro tail
      rfl) suffix1246
  | decide +kernel

theorem ok_root_8_11_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.r.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_3.l T3_8.r T4_11.l T5_0.l suffix1246 = some suffix1249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.r.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_3.l T3_8.r T4_11.l T5_0.l ([0, 21, 6750259617132110] ++ tail) = some tail from by
      intro tail
      rfl) suffix1249
  | decide +kernel

theorem ok_root_8_11_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.r.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_3.l T3_8.r T4_11.l T5_0.r suffix1249 = some suffix1258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.r.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_3.l T3_8.r T4_11.l T5_0.r ([0, 21, 21, 7189245044510246, 7742274910461446, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1258
  | decide +kernel

theorem ok_root_8_11_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.r.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_3.l T3_8.r T4_11.r T5_0.l suffix1258 = some suffix1262 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.r.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_3.l T3_8.r T4_11.r T5_0.l ([0, 915207087797284670, 2134794181863595582, 6645152720219926] ++ tail) = some tail from by
      intro tail
      rfl) suffix1262
  | decide +kernel

theorem ok_root_8_11_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.r.v).add T4_11.r.v).add T5_0.r.v) T1_9.l T2_3.l T3_8.r T4_11.r T5_0.r suffix1262 = some suffix1299 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.r.v).add T4_11.r.v).add T5_0.r.v) T1_9.l T2_3.l T3_8.r T4_11.r T5_0.r ([0, 546619352422563838, 871387819069677102, 1757928751607323958, 0, 21, 21, 1487102376576925694, 1577565160137039622, 21, 808003871753674750, 87, 87, 87, 87, 249865680815591422, 87, 87, 87, 975, 87, 975, 87, 975, 87, 1087463535165840902, 2089951425596497598, 2126898379848948958, 6978803877572342, 7400248541142750, 789532677283299326, 835104437323177846, 1712769361128725998, 1866436359313431710, 2531830971670469846, 2487352986406231042, 1812252915478306094] ++ tail) = some tail from by
      intro tail
      rfl) suffix1299
  | decide +kernel

theorem ok_root_8_11_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_3.r T3_8.l T4_11.l T5_0.l suffix1299 = some suffix1406 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_3.r T3_8.l T4_11.l T5_0.l ([0, 1675963159246010330, 860193893252016330, 1747403680810883182, 465800864095501058, 0, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 1513807605111257946, 0, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 5, 1765918451412498254, 17, 1307982378232182850, 0, 975, 975, 975, 5, 975, 975, 975, 5, 975, 5, 663, 975, 975, 975, 975, 975, 975, 17, 0, 975, 975, 975, 663, 975, 975, 975, 975, 975, 975, 663, 663, 663, 663, 975, 975, 975, 975, 975, 975, 975, 975, 663, 663, 663, 663, 1828468075216529618, 17, 4707558308187650, 914237479281556730, 1495213986210117902, 783944268979895250, 1526726628904094522] ++ tail) = some tail from by
      intro tail
      rfl) suffix1406
  | decide +kernel

theorem ok_root_8_11_0_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_8.l.l T4_11.l.l T5_0.r.l suffix1407 = some suffix1422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_8.l.l T4_11.l.l T5_0.r.l ([0, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975] ++ tail) = some tail from by
      intro tail
      rfl) suffix1422
  | decide +kernel

theorem ok_root_8_11_0_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_8.l.l T4_11.l.l T5_0.r.r suffix1422 = some suffix1423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_8.l.l T4_11.l.l T5_0.r.r ([1226612062389413318] ++ tail) = some tail from by
      intro tail
      rfl) suffix1423
  | decide +kernel

theorem ok_root_8_11_0_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_8.l.l T4_11.l.r T5_0.r.l suffix1423 = some suffix1448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_8.l.l T4_11.l.r T5_0.r.l ([0, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975] ++ tail) = some tail from by
      intro tail
      rfl) suffix1448
  | decide +kernel

theorem ok_root_8_11_0_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_8.l.l T4_11.l.r T5_0.r.r suffix1448 = some suffix1467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_8.l.l T4_11.l.r T5_0.r.r ([0, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975] ++ tail) = some tail from by
      intro tail
      rfl) suffix1467
  | decide +kernel

theorem ok_root_8_11_0_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_8.l.r T4_11.l.l T5_0.r.l suffix1467 = some suffix1491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_8.l.r T4_11.l.l T5_0.r.l ([0, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975] ++ tail) = some tail from by
      intro tail
      rfl) suffix1491
  | decide +kernel

theorem ok_root_8_11_0_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_8.l.r T4_11.l.l T5_0.r.r suffix1491 = some suffix1492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_8.l.r T4_11.l.l T5_0.r.r ([1480685929132648402] ++ tail) = some tail from by
      intro tail
      rfl) suffix1492
  | decide +kernel

theorem ok_root_8_11_0_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_8.l.r T4_11.l.r T5_0.r.l suffix1492 = some suffix1525 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_8.l.r T4_11.l.r T5_0.r.l ([0, 975, 975, 975, 87, 975, 975, 87, 87, 975, 975, 975, 87, 975, 975, 87, 87, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix1525
  | decide +kernel

theorem ok_root_8_11_0_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_8.l.r T4_11.l.r T5_0.r.r suffix1525 = some suffix1558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_8.l.r T4_11.l.r T5_0.r.r ([0, 975, 975, 87, 975, 975, 975, 87, 87, 975, 975, 87, 87, 975, 975, 87, 87, 975, 975, 975, 975, 975, 975, 87, 975, 975, 975, 975, 975, 975, 975, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix1558
  | decide +kernel

theorem ok_root_8_11_0_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_8.l.l T4_11.l.l T5_0.r.l suffix1558 = some suffix1559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_8.l.l T4_11.l.l T5_0.r.l ([1689686540789216650] ++ tail) = some tail from by
      intro tail
      rfl) suffix1559
  | decide +kernel

theorem ok_root_8_11_0_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.r T3_8.l.l T4_11.l.l T5_0.r.r suffix1559 = some suffix1560 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.r T3_8.l.l T4_11.l.l T5_0.r.r ([3101388058472948262] ++ tail) = some tail from by
      intro tail
      rfl) suffix1560
  | decide +kernel

theorem ok_root_8_11_0_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_8.l.l T4_11.l.r T5_0.r.l suffix1560 = some suffix1574 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_8.l.l T4_11.l.r T5_0.r.l ([0, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975] ++ tail) = some tail from by
      intro tail
      rfl) suffix1574
  | decide +kernel

theorem ok_root_8_11_0_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.r T3_8.l.l T4_11.l.r T5_0.r.r suffix1574 = some suffix1575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.r T3_8.l.l T4_11.l.r T5_0.r.r ([4068677203022700590] ++ tail) = some tail from by
      intro tail
      rfl) suffix1575
  | decide +kernel

theorem ok_root_8_11_0_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_8.l.r T4_11.l.l T5_0.r.l suffix1575 = some suffix1599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_8.l.r T4_11.l.l T5_0.r.l ([0, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 5, 5, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975] ++ tail) = some tail from by
      intro tail
      rfl) suffix1599
  | decide +kernel

theorem ok_root_8_11_0_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.r T3_8.l.r T4_11.l.l T5_0.r.r suffix1599 = some suffix1600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.r T3_8.l.r T4_11.l.l T5_0.r.r ([2210154718987699450] ++ tail) = some tail from by
      intro tail
      rfl) suffix1600
  | decide +kernel

theorem ok_root_8_11_0_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_8.l.r T4_11.l.r T5_0.r.l suffix1600 = some suffix1633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_8.l.r T4_11.l.r T5_0.r.l ([0, 975, 975, 975, 975, 975, 975, 975, 87, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975] ++ tail) = some tail from by
      intro tail
      rfl) suffix1633
  | decide +kernel

theorem ok_root_8_11_0_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.r T3_8.l.r T4_11.l.r T5_0.r.r suffix1633 = some suffix1666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.r T3_8.l.r T4_11.l.r T5_0.r.r ([0, 975, 975, 87, 975, 975, 975, 87, 87, 975, 975, 975, 975, 975, 975, 87, 87, 975, 975, 975, 975, 975, 975, 87, 87, 975, 975, 975, 975, 975, 975, 975, 975] ++ tail) = some tail from by
      intro tail
      rfl) suffix1666
  | decide +kernel

theorem ok_root_8_11_0_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.l T3_8.l.l T4_11.l.l T5_0.r.l suffix1666 = some suffix1667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.l T3_8.l.l T4_11.l.l T5_0.r.l ([1031994127701608686] ++ tail) = some tail from by
      intro tail
      rfl) suffix1667
  | decide +kernel

theorem ok_root_8_11_0_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.l T3_8.l.l T4_11.l.l T5_0.r.r suffix1667 = some suffix1668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.l T3_8.l.l T4_11.l.l T5_0.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1668
  | decide +kernel

theorem ok_root_8_11_0_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.l T3_8.l.l T4_11.l.r T5_0.r.l suffix1668 = some suffix1669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.l T3_8.l.l T4_11.l.r T5_0.r.l ([1526796874418972918] ++ tail) = some tail from by
      intro tail
      rfl) suffix1669
  | decide +kernel

theorem ok_root_8_11_0_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.l T3_8.l.l T4_11.l.r T5_0.r.r suffix1669 = some suffix1670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.l T3_8.l.l T4_11.l.r T5_0.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1670
  | decide +kernel

theorem ok_root_8_11_0_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.l T3_8.l.r T4_11.l.l T5_0.r.l suffix1670 = some suffix1671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.l T3_8.l.r T4_11.l.l T5_0.r.l ([81967488043219958] ++ tail) = some tail from by
      intro tail
      rfl) suffix1671
  | decide +kernel

theorem ok_root_8_11_0_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.l T3_8.l.r T4_11.l.l T5_0.r.r suffix1671 = some suffix1672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.l T3_8.l.r T4_11.l.l T5_0.r.r ([1669524921200716162] ++ tail) = some tail from by
      intro tail
      rfl) suffix1672
  | decide +kernel

theorem ok_root_8_11_0_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.l T3_8.l.r T4_11.l.r T5_0.r.l suffix1672 = some suffix1684 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.l T3_8.l.r T4_11.l.r T5_0.r.l ([0, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975] ++ tail) = some tail from by
      intro tail
      rfl) suffix1684
  | decide +kernel

theorem ok_root_8_11_0_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.l T3_8.l.r T4_11.l.r T5_0.r.r suffix1684 = some suffix1693 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.l T3_8.l.r T4_11.l.r T5_0.r.r ([0, 975, 975, 975, 975, 975, 975, 975, 975] ++ tail) = some tail from by
      intro tail
      rfl) suffix1693
  | decide +kernel

theorem ok_root_8_11_0_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.r T3_8.l.l T4_11.l.l T5_0.r.l suffix1693 = some suffix1694 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.r T3_8.l.l T4_11.l.l T5_0.r.l ([1468565651986417522] ++ tail) = some tail from by
      intro tail
      rfl) suffix1694
  | decide +kernel

theorem ok_root_8_11_0_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.r T3_8.l.l T4_11.l.l T5_0.r.r suffix1694 = some suffix1694 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.r T3_8.l.l T4_11.l.l T5_0.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1694
  | decide +kernel

theorem ok_root_8_11_0_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.r T3_8.l.l T4_11.l.r T5_0.r.l suffix1694 = some suffix1695 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.r T3_8.l.l T4_11.l.r T5_0.r.l ([2143719229175895902] ++ tail) = some tail from by
      intro tail
      rfl) suffix1695
  | decide +kernel

theorem ok_root_8_11_0_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.r T3_8.l.l T4_11.l.r T5_0.r.r suffix1695 = some suffix1696 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.r T3_8.l.l T4_11.l.r T5_0.r.r ([3681209554501739578] ++ tail) = some tail from by
      intro tail
      rfl) suffix1696
  | decide +kernel

theorem ok_root_8_11_0_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.r T3_8.l.r T4_11.l.l T5_0.r.l suffix1696 = some suffix1697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.r T3_8.l.r T4_11.l.l T5_0.r.l ([554646926818015830] ++ tail) = some tail from by
      intro tail
      rfl) suffix1697
  | decide +kernel

theorem ok_root_8_11_0_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.r T3_8.l.r T4_11.l.l T5_0.r.r suffix1697 = some suffix1698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.r T3_8.l.r T4_11.l.l T5_0.r.r ([2200923219670656770] ++ tail) = some tail from by
      intro tail
      rfl) suffix1698
  | decide +kernel

theorem ok_root_8_11_0_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.r T3_8.l.r T4_11.l.r T5_0.r.l suffix1698 = some suffix1716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.r T3_8.l.r T4_11.l.r T5_0.r.l ([0, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975] ++ tail) = some tail from by
      intro tail
      rfl) suffix1716
  | decide +kernel

theorem ok_root_8_11_0_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.r T3_8.l.r T4_11.l.r T5_0.r.r suffix1716 = some suffix1732 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.r T3_8.l.r T4_11.l.r T5_0.r.r ([0, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975] ++ tail) = some tail from by
      intro tail
      rfl) suffix1732
  | decide +kernel

theorem ok_root_8_11_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.l.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_3.r T3_8.l T4_11.l T5_0.r suffix1406 = some suffix1732 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_3.r T3_8.l T4_11.l T5_0.r suffix1407 = some suffix1732
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1666)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1558)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1467)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1423)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1422)
            · exact ok_root_8_11_0_b9_b0
            · exact ok_root_8_11_0_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1448)
            · exact ok_root_8_11_0_b9_b2
            · exact ok_root_8_11_0_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1492)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1491)
            · exact ok_root_8_11_0_b9_b4
            · exact ok_root_8_11_0_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1525)
            · exact ok_root_8_11_0_b9_b6
            · exact ok_root_8_11_0_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1575)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1560)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1559)
            · exact ok_root_8_11_0_b9_b8
            · exact ok_root_8_11_0_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1574)
            · exact ok_root_8_11_0_b9_b10
            · exact ok_root_8_11_0_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1600)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1599)
            · exact ok_root_8_11_0_b9_b12
            · exact ok_root_8_11_0_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1633)
            · exact ok_root_8_11_0_b9_b14
            · exact ok_root_8_11_0_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1693)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1670)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1668)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1667)
            · exact ok_root_8_11_0_b9_b16
            · exact ok_root_8_11_0_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1669)
            · exact ok_root_8_11_0_b9_b18
            · exact ok_root_8_11_0_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1672)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1671)
            · exact ok_root_8_11_0_b9_b20
            · exact ok_root_8_11_0_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1684)
            · exact ok_root_8_11_0_b9_b22
            · exact ok_root_8_11_0_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1696)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1694)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1694)
            · exact ok_root_8_11_0_b9_b24
            · exact ok_root_8_11_0_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1695)
            · exact ok_root_8_11_0_b9_b26
            · exact ok_root_8_11_0_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1698)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1697)
            · exact ok_root_8_11_0_b9_b28
            · exact ok_root_8_11_0_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1716)
            · exact ok_root_8_11_0_b9_b30
            · exact ok_root_8_11_0_b9_b31

theorem ok_root_8_11_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_3.r T3_8.l T4_11.r T5_0.l suffix1732 = some suffix1756 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_3.r T3_8.l T4_11.r T5_0.l ([0, 0, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 17, 0, 975, 975, 975, 975, 975, 975, 975, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1756
  | decide +kernel

theorem ok_root_8_11_0_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_8.l.l T4_11.r.l T5_0.r.l suffix1757 = some suffix1758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_8.l.l T4_11.r.l T5_0.r.l ([3706469858193729274] ++ tail) = some tail from by
      intro tail
      rfl) suffix1758
  | decide +kernel

theorem ok_root_8_11_0_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_8.l.l T4_11.r.l T5_0.r.r suffix1758 = some suffix1759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_8.l.l T4_11.r.l T5_0.r.r ([4004251813112812946] ++ tail) = some tail from by
      intro tail
      rfl) suffix1759
  | decide +kernel

theorem ok_root_8_11_0_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_8.l.l T4_11.r.r T5_0.r.l suffix1759 = some suffix1760 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_8.l.l T4_11.r.r T5_0.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1760
  | decide +kernel

theorem ok_root_8_11_0_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_8.l.l T4_11.r.r T5_0.r.r suffix1760 = some suffix1761 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_8.l.l T4_11.r.r T5_0.r.r ([4012714444328826602] ++ tail) = some tail from by
      intro tail
      rfl) suffix1761
  | decide +kernel

theorem ok_root_8_11_0_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_8.l.r T4_11.r.l T5_0.r.l suffix1761 = some suffix1792 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_8.l.r T4_11.r.l T5_0.r.l ([0, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 975, 975, 87, 975, 87, 87, 87, 975, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix1792
  | decide +kernel

theorem ok_root_8_11_0_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_8.l.r T4_11.r.l T5_0.r.r suffix1792 = some suffix1825 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_8.l.r T4_11.r.l T5_0.r.r ([0, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 975, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix1825
  | decide +kernel

theorem ok_root_8_11_0_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_8.l.r T4_11.r.r T5_0.r.l suffix1825 = some suffix1826 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_8.l.r T4_11.r.r T5_0.r.l ([3332671522439412138] ++ tail) = some tail from by
      intro tail
      rfl) suffix1826
  | decide +kernel

theorem ok_root_8_11_0_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_8.l.r T4_11.r.r T5_0.r.r suffix1826 = some suffix1859 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_8.l.r T4_11.r.r T5_0.r.r ([0, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 17, 17, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix1859
  | decide +kernel

theorem ok_root_8_11_0_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_8.l.l T4_11.r.l T5_0.r.l suffix1859 = some suffix1860 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_8.l.l T4_11.r.l T5_0.r.l ([4129808033949827998] ++ tail) = some tail from by
      intro tail
      rfl) suffix1860
  | decide +kernel

theorem ok_root_8_11_0_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.r T3_8.l.l T4_11.r.l T5_0.r.r suffix1860 = some suffix1861 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.r T3_8.l.l T4_11.r.l T5_0.r.r ([4607830482042544430] ++ tail) = some tail from by
      intro tail
      rfl) suffix1861
  | decide +kernel

theorem ok_root_8_11_0_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_8.l.l T4_11.r.r T5_0.r.l suffix1861 = some suffix1862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_8.l.l T4_11.r.r T5_0.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1862
  | decide +kernel

theorem ok_root_8_11_0_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.r T3_8.l.l T4_11.r.r T5_0.r.r suffix1862 = some suffix1863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.r T3_8.l.l T4_11.r.r T5_0.r.r ([4445059742235583430] ++ tail) = some tail from by
      intro tail
      rfl) suffix1863
  | decide +kernel

theorem ok_root_8_11_0_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_8.l.r T4_11.r.l T5_0.r.l suffix1863 = some suffix1893 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_8.l.r T4_11.r.l T5_0.r.l ([0, 975, 87, 87, 87, 87, 87, 87, 87, 975, 975, 87, 975, 87, 87, 87, 975, 975, 87, 975, 87, 87, 87, 975, 975, 975, 975, 87, 975, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix1893
  | decide +kernel

theorem ok_root_8_11_0_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.r T3_8.l.r T4_11.r.l T5_0.r.r suffix1893 = some suffix1926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.r T3_8.l.r T4_11.r.l T5_0.r.r ([0, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 975, 975, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix1926
  | decide +kernel

theorem ok_root_8_11_0_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_8.l.r T4_11.r.r T5_0.r.l suffix1926 = some suffix1927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_8.l.r T4_11.r.r T5_0.r.l ([3643419737596757850] ++ tail) = some tail from by
      intro tail
      rfl) suffix1927
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_03
