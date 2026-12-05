import KernelAtlas.X.SC175.PhysicalParts.Cell00_00.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_3_9 : run_root_8_3 T5_9 suffix674 = some suffix825 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_9 ([0, 9, 1848555174040734602, 431341946341616266, 0, 9, 9, 683472800248396098, 9, 1318422949764994810, 9, 935335871533603202, 9, 0, 295526267168951558, 159873384830357366, 7770390950956142, 8038118073027522, 7401093048446478, 7638749700353118, 7348496338431342, 0, 961838886356192082, 9, 1587645540125813130, 9, 718011875008237134, 7620874331409790, 1523909617022110706, 367750505938259142, 1096946737738484434, 9, 898445684463160430, 1452229911387065066, 592921579544816562, 125017903764228954, 8205174794144602, 0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 9, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 8486580573731458, 0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 7374712885800494, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 7994051825871950, 0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 8178640570035154, 575004084087491266, 8064754722540402, 1124372642249505010, 368335012333050466, 70442974104407278, 7897543483247622, 799920199845288610, 8055846977199010, 8319446341790774, 7506619896875890, 502849733026470610, 8047050859027378] ++ tail) = some tail from by
      intro tail
      rfl) suffix825
  | decide +kernel

theorem ok_root_8_3_10 : run_root_8_3 T5_10 suffix825 = some suffix826 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_10 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix826
  | decide +kernel

theorem ok_root_8_3_11 : run_root_8_3 T5_11 suffix826 = some suffix826 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix826
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix122 = some suffix826 := by
  have h12 : allH [] run_root_8_3 suffix826 = some suffix826 := rfl
  have h11 := prepend (f := run_root_8_3) ok_root_8_3_11 h12
  have h10 := prepend (f := run_root_8_3) ok_root_8_3_10 h11
  have h9 := prepend (f := run_root_8_3) ok_root_8_3_9 h10
  have h8 := prepend (f := run_root_8_3) ok_root_8_3_8 h9
  have h7 := prepend (f := run_root_8_3) ok_root_8_3_7 h8
  have h6 := prepend (f := run_root_8_3) ok_root_8_3_6 h7
  have h5 := prepend (f := run_root_8_3) ok_root_8_3_5 h6
  have h4 := prepend (f := run_root_8_3) ok_root_8_3_4 h5
  have h3 := prepend (f := run_root_8_3) ok_root_8_3_3 h4
  have h2 := prepend (f := run_root_8_3) ok_root_8_3_2 h3
  have h1 := prepend (f := run_root_8_3) ok_root_8_3_1 h2
  have h0 := prepend (f := run_root_8_3) ok_root_8_3_0 h1
  exact h0

noncomputable def run_root_8_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_0.v).add T3_8.v).add T4_4.v).add v.v) T1_0 T2_0 T3_8 T4_4 v

theorem ok_root_8_4_0 : run_root_8_4 T5_0 suffix826 = some suffix826 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix826
  | decide +kernel

theorem ok_root_8_4_1 : run_root_8_4 T5_1 suffix826 = some suffix826 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix826
  | decide +kernel

theorem ok_root_8_4_2 : run_root_8_4 T5_2 suffix826 = some suffix826 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix826
  | decide +kernel

theorem ok_root_8_4_3 : run_root_8_4 T5_3 suffix826 = some suffix826 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix826
  | decide +kernel

theorem ok_root_8_4_4 : run_root_8_4 T5_4 suffix826 = some suffix826 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix826
  | decide +kernel

theorem ok_root_8_4_5 : run_root_8_4 T5_5 suffix826 = some suffix826 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix826
  | decide +kernel

theorem ok_root_8_4_6 : run_root_8_4 T5_6 suffix826 = some suffix826 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix826
  | decide +kernel

theorem ok_root_8_4_7 : run_root_8_4 T5_7 suffix826 = some suffix826 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix826
  | decide +kernel

theorem ok_root_8_4_8 : run_root_8_4 T5_8 suffix826 = some suffix944 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_8 ([0, 3877607658981263474, 3618777759799914502, 4382010724581916814, 0, 4463075885744960094, 3423808423546057946, 4121707941625221566, 3958672247352395242, 3751507187460548354, 4264916901738103782, 4273924478006723642, 3850586173540451810, 3180139363882190706, 3679968399157671194, 4130947607313969158, 3442802903671107662, 3636518608344559622, 4580168850161058278, 0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 783, 155, 155, 155, 783, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 4526723209255395334, 0, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 4049755926959828998, 2785339123856700318, 4327967819958313494, 0, 783, 155, 783, 783, 783, 155, 783, 783, 2424699524694103810, 227, 2523374371094976442, 783, 783, 155, 155, 783, 783, 155, 155, 783, 155, 3117910939940729866, 2307975138361415162, 2641276566310179874, 227, 227, 227, 783, 4382564542546481158, 3770827092409708726, 4527066187162079238, 3162652679414985654] ++ tail) = some tail from by
      intro tail
      rfl) suffix944
  | decide +kernel

theorem ok_root_8_4_9 : run_root_8_4 T5_9 suffix944 = some suffix1128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_9 ([0, 2604790256488852106, 9, 3135950966519228890, 2335910907029296754, 9, 0, 2199950251235891106, 9, 9, 2289292614738741626, 1070030413917768482, 3018646884155848450, 1749792362415110514, 1965499376800344410, 9, 2451747295988979650, 9, 1777631610284012882, 665906358238402658, 2669141743131161118, 1444852982934779354, 0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 1099, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 0, 155, 683, 683, 683, 155, 683, 683, 683, 683, 683, 683, 683, 155, 683, 683, 683, 155, 683, 155, 683, 155, 683, 155, 683, 155, 683, 683, 683, 155, 683, 155, 683, 0, 783, 683, 1099, 1099, 783, 783, 783, 1099, 783, 1099, 1099, 1099, 783, 783, 783, 783, 783, 683, 783, 1099, 155, 683, 783, 783, 783, 1099, 783, 1099, 783, 783, 783, 783, 0, 683, 683, 1099, 683, 683, 683, 1099, 683, 1099, 1099, 1099, 683, 1099, 1099, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 1099, 1099, 683, 683, 1099, 683, 1678262430879643362, 9, 1470868295630837802, 440357275970132546, 2146328860151223674, 1052701517959174266, 0, 9, 9, 9, 9, 8450924358933290, 9, 8767402824743538, 9, 8301759742270242, 9, 0, 3707455640096461978, 9, 3465601329408241854, 2011958755545052386, 2821736691146945238, 1660520230217815698, 0, 693156035946215570, 0, 1506818005121898626, 710313923486931482, 1984155439129409194, 9, 710392882165537578] ++ tail) = some tail from by
      intro tail
      rfl) suffix1128
  | decide +kernel

theorem ok_root_8_4_10 : run_root_8_4 T5_10 suffix1128 = some suffix1130 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_10 ([0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1130
  | decide +kernel

theorem ok_root_8_4_11 : run_root_8_4 T5_11 suffix1130 = some suffix1130 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1130
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix826 = some suffix1130 := by
  have h12 : allH [] run_root_8_4 suffix1130 = some suffix1130 := rfl
  have h11 := prepend (f := run_root_8_4) ok_root_8_4_11 h12
  have h10 := prepend (f := run_root_8_4) ok_root_8_4_10 h11
  have h9 := prepend (f := run_root_8_4) ok_root_8_4_9 h10
  have h8 := prepend (f := run_root_8_4) ok_root_8_4_8 h9
  have h7 := prepend (f := run_root_8_4) ok_root_8_4_7 h8
  have h6 := prepend (f := run_root_8_4) ok_root_8_4_6 h7
  have h5 := prepend (f := run_root_8_4) ok_root_8_4_5 h6
  have h4 := prepend (f := run_root_8_4) ok_root_8_4_4 h5
  have h3 := prepend (f := run_root_8_4) ok_root_8_4_3 h4
  have h2 := prepend (f := run_root_8_4) ok_root_8_4_2 h3
  have h1 := prepend (f := run_root_8_4) ok_root_8_4_1 h2
  have h0 := prepend (f := run_root_8_4) ok_root_8_4_0 h1
  exact h0

theorem ok_root_8_5 : run_root_8 T4_5 suffix1130 = some suffix1132 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1132
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix1132 = some suffix1132 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1132
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix1132 = some suffix1132 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1132
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix1132 = some suffix1132 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1132
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix1132 = some suffix1134 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([3985874793863514698, 4219877832770914658] ++ tail) = some tail from by
      intro tail
      rfl) suffix1134
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix1134 = some suffix1134 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1134
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix1134 = some suffix1134 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1134
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix110 = some suffix1134 := by
  have h12 : allH [] run_root_8 suffix1134 = some suffix1134 := rfl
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

noncomputable def run_root_9 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_0.v).add T3_9.v).add v.v) T1_0 T2_0 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix1134 = some suffix1134 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1134
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix1134 = some suffix1134 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1134
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix1134 = some suffix1136 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([3269621136321710426, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1136
  | decide +kernel

noncomputable def run_root_9_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_0.v).add T3_9.v).add T4_3.v).add v.v) T1_0 T2_0 T3_9 T4_3 v

theorem ok_root_9_3_0 : run_root_9_3 T5_0 suffix1136 = some suffix1136 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1136
  | decide +kernel

theorem ok_root_9_3_1 : run_root_9_3 T5_1 suffix1136 = some suffix1136 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1136
  | decide +kernel

theorem ok_root_9_3_2 : run_root_9_3 T5_2 suffix1136 = some suffix1136 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1136
  | decide +kernel

theorem ok_root_9_3_3 : run_root_9_3 T5_3 suffix1136 = some suffix1136 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1136
  | decide +kernel

theorem ok_root_9_3_4 : run_root_9_3 T5_4 suffix1136 = some suffix1137 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_4 ([4300943437383515090] ++ tail) = some tail from by
      intro tail
      rfl) suffix1137
  | decide +kernel

theorem ok_root_9_3_5 : run_root_9_3 T5_5 suffix1137 = some suffix1138 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_5 ([3233591132816656266] ++ tail) = some tail from by
      intro tail
      rfl) suffix1138
  | decide +kernel

theorem ok_root_9_3_6 : run_root_9_3 T5_6 suffix1138 = some suffix1139 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_6 ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1139
  | decide +kernel

theorem ok_root_9_3_7 : run_root_9_3 T5_7 suffix1139 = some suffix1142 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_7 ([0, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1142
  | decide +kernel

theorem ok_root_9_3_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_9.l.v).add T4_3.l.v).add T5_8.l.v) T1_0.l T2_0.l T3_9.l T4_3.l T5_8.l suffix1143 = some suffix1143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_9.l.v).add T4_3.l.v).add T5_8.l.v) T1_0.l T2_0.l T3_9.l T4_3.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1143
  | decide +kernel

theorem ok_root_9_3_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_9.l.v).add T4_3.l.v).add T5_8.r.v) T1_0.l T2_0.l T3_9.l T4_3.l T5_8.r suffix1143 = some suffix1143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_9.l.v).add T4_3.l.v).add T5_8.r.v) T1_0.l T2_0.l T3_9.l T4_3.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1143
  | decide +kernel

theorem ok_root_9_3_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_9.l.v).add T4_3.r.v).add T5_8.l.v) T1_0.l T2_0.l T3_9.l T4_3.r T5_8.l suffix1143 = some suffix1144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_9.l.v).add T4_3.r.v).add T5_8.l.v) T1_0.l T2_0.l T3_9.l T4_3.r T5_8.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1144
  | decide +kernel

theorem ok_root_9_3_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_9.l.v).add T4_3.r.v).add T5_8.r.v) T1_0.l T2_0.l T3_9.l T4_3.r T5_8.r suffix1144 = some suffix1145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_9.l.v).add T4_3.r.v).add T5_8.r.v) T1_0.l T2_0.l T3_9.l T4_3.r T5_8.r ([3332671710512450210] ++ tail) = some tail from by
      intro tail
      rfl) suffix1145
  | decide +kernel

theorem ok_root_9_3_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_9.r.v).add T4_3.l.v).add T5_8.l.v) T1_0.l T2_0.l T3_9.r T4_3.l T5_8.l suffix1145 = some suffix1145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_9.r.v).add T4_3.l.v).add T5_8.l.v) T1_0.l T2_0.l T3_9.r T4_3.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1145
  | decide +kernel

theorem ok_root_9_3_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_9.r.v).add T4_3.l.v).add T5_8.r.v) T1_0.l T2_0.l T3_9.r T4_3.l T5_8.r suffix1145 = some suffix1145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_9.r.v).add T4_3.l.v).add T5_8.r.v) T1_0.l T2_0.l T3_9.r T4_3.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1145
  | decide +kernel

theorem ok_root_9_3_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_9.r.v).add T4_3.r.v).add T5_8.l.v) T1_0.l T2_0.l T3_9.r T4_3.r T5_8.l suffix1145 = some suffix1145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_9.r.v).add T4_3.r.v).add T5_8.l.v) T1_0.l T2_0.l T3_9.r T4_3.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1145
  | decide +kernel

theorem ok_root_9_3_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_9.r.v).add T4_3.r.v).add T5_8.r.v) T1_0.l T2_0.l T3_9.r T4_3.r T5_8.r suffix1145 = some suffix1146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_9.r.v).add T4_3.r.v).add T5_8.r.v) T1_0.l T2_0.l T3_9.r T4_3.r T5_8.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1146
  | decide +kernel

theorem ok_root_9_3_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_9.l.v).add T4_3.l.v).add T5_8.l.v) T1_0.l T2_0.r T3_9.l T4_3.l T5_8.l suffix1146 = some suffix1146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_9.l.v).add T4_3.l.v).add T5_8.l.v) T1_0.l T2_0.r T3_9.l T4_3.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1146
  | decide +kernel

theorem ok_root_9_3_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_9.l.v).add T4_3.l.v).add T5_8.r.v) T1_0.l T2_0.r T3_9.l T4_3.l T5_8.r suffix1146 = some suffix1146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_9.l.v).add T4_3.l.v).add T5_8.r.v) T1_0.l T2_0.r T3_9.l T4_3.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1146
  | decide +kernel

theorem ok_root_9_3_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_9.l.v).add T4_3.r.v).add T5_8.l.v) T1_0.l T2_0.r T3_9.l T4_3.r T5_8.l suffix1146 = some suffix1146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_9.l.v).add T4_3.r.v).add T5_8.l.v) T1_0.l T2_0.r T3_9.l T4_3.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1146
  | decide +kernel

theorem ok_root_9_3_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_9.l.v).add T4_3.r.v).add T5_8.r.v) T1_0.l T2_0.r T3_9.l T4_3.r T5_8.r suffix1146 = some suffix1146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_9.l.v).add T4_3.r.v).add T5_8.r.v) T1_0.l T2_0.r T3_9.l T4_3.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1146
  | decide +kernel

theorem ok_root_9_3_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_9.r.v).add T4_3.l.v).add T5_8.l.v) T1_0.l T2_0.r T3_9.r T4_3.l T5_8.l suffix1146 = some suffix1146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_9.r.v).add T4_3.l.v).add T5_8.l.v) T1_0.l T2_0.r T3_9.r T4_3.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1146
  | decide +kernel

theorem ok_root_9_3_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_9.r.v).add T4_3.l.v).add T5_8.r.v) T1_0.l T2_0.r T3_9.r T4_3.l T5_8.r suffix1146 = some suffix1146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_9.r.v).add T4_3.l.v).add T5_8.r.v) T1_0.l T2_0.r T3_9.r T4_3.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1146
  | decide +kernel

theorem ok_root_9_3_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_9.r.v).add T4_3.r.v).add T5_8.l.v) T1_0.l T2_0.r T3_9.r T4_3.r T5_8.l suffix1146 = some suffix1146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_9.r.v).add T4_3.r.v).add T5_8.l.v) T1_0.l T2_0.r T3_9.r T4_3.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1146
  | decide +kernel

theorem ok_root_9_3_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_9.r.v).add T4_3.r.v).add T5_8.r.v) T1_0.l T2_0.r T3_9.r T4_3.r T5_8.r suffix1146 = some suffix1146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_9.r.v).add T4_3.r.v).add T5_8.r.v) T1_0.l T2_0.r T3_9.r T4_3.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1146
  | decide +kernel

theorem ok_root_9_3_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_9.l.v).add T4_3.l.v).add T5_8.l.v) T1_0.r T2_0.l T3_9.l T4_3.l T5_8.l suffix1146 = some suffix1147 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_9.l.v).add T4_3.l.v).add T5_8.l.v) T1_0.r T2_0.l T3_9.l T4_3.l T5_8.l ([3395722432576248210] ++ tail) = some tail from by
      intro tail
      rfl) suffix1147
  | decide +kernel

theorem ok_root_9_3_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_9.l.v).add T4_3.l.v).add T5_8.r.v) T1_0.r T2_0.l T3_9.l T4_3.l T5_8.r suffix1147 = some suffix1157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_9.l.v).add T4_3.l.v).add T5_8.r.v) T1_0.r T2_0.l T3_9.l T4_3.l T5_8.r ([0, 3161535303090002810, 2405168489339125230, 2540522408675122358, 3008413096424389646, 1811220992765206198, 3179628686643043290, 2423674756889845030, 2801247753572326362, 1496180236038790646] ++ tail) = some tail from by
      intro tail
      rfl) suffix1157
  | decide +kernel

theorem ok_root_9_3_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_9.l.v).add T4_3.r.v).add T5_8.l.v) T1_0.r T2_0.l T3_9.l T4_3.r T5_8.l suffix1157 = some suffix1172 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_9.l.v).add T4_3.r.v).add T5_8.l.v) T1_0.r T2_0.l T3_9.l T4_3.r T5_8.l ([0, 17, 17, 17, 17, 17, 3571362543006849242, 17, 3769520789130626922, 17, 17, 3490297878261516434, 3688456141565142826, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1172
  | decide +kernel

theorem ok_root_9_3_8_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_0.l.l T3_9.l.l T4_3.r.l T5_8.r.l suffix1173 = some suffix1174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_0.l.l T3_9.l.l T4_3.r.l T5_8.r.l ([3359693514770192970] ++ tail) = some tail from by
      intro tail
      rfl) suffix1174
  | decide +kernel

theorem ok_root_9_3_8_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_0.l.l T3_9.l.l T4_3.r.l T5_8.r.r suffix1174 = some suffix1175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_0.l.l T3_9.l.l T4_3.r.l T5_8.r.r ([2855290845719714974] ++ tail) = some tail from by
      intro tail
      rfl) suffix1175
  | decide +kernel

theorem ok_root_9_3_8_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_0.l.l T3_9.l.l T4_3.r.r T5_8.r.l suffix1175 = some suffix1176 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_0.l.l T3_9.l.l T4_3.r.r T5_8.r.l ([3535333762706778394] ++ tail) = some tail from by
      intro tail
      rfl) suffix1176
  | decide +kernel

theorem ok_root_9_3_8_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_0.l.l T3_9.l.l T4_3.r.r T5_8.r.r suffix1176 = some suffix1177 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_0.l.l T3_9.l.l T4_3.r.r T5_8.r.r ([3206571341651405522] ++ tail) = some tail from by
      intro tail
      rfl) suffix1177
  | decide +kernel

theorem ok_root_9_3_8_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_0.l.l T3_9.l.r T4_3.r.l T5_8.r.l suffix1177 = some suffix1178 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_0.l.l T3_9.l.r T4_3.r.l T5_8.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1178
  | decide +kernel

theorem ok_root_9_3_8_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_0.l.l T3_9.l.r T4_3.r.l T5_8.r.r suffix1178 = some suffix1179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_0.l.l T3_9.l.r T4_3.r.l T5_8.r.r ([3107492004574452806] ++ tail) = some tail from by
      intro tail
      rfl) suffix1179
  | decide +kernel

theorem ok_root_9_3_8_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_0.l.l T3_9.l.r T4_3.r.r T5_8.r.l suffix1179 = some suffix1180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_0.l.l T3_9.l.r T4_3.r.r T5_8.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1180
  | decide +kernel

theorem ok_root_9_3_8_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_0.l.l T3_9.l.r T4_3.r.r T5_8.r.r suffix1180 = some suffix1181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_0.l.l T3_9.l.r T4_3.r.r T5_8.r.r ([3287635817711639338] ++ tail) = some tail from by
      intro tail
      rfl) suffix1181
  | decide +kernel

theorem ok_root_9_3_8_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_0.l.r T3_9.l.l T4_3.r.l T5_8.r.l suffix1181 = some suffix1182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_0.l.r T3_9.l.l T4_3.r.l T5_8.r.l ([3242600095846582826] ++ tail) = some tail from by
      intro tail
      rfl) suffix1182
  | decide +kernel

theorem ok_root_9_3_8_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_0.l.r T3_9.l.l T4_3.r.l T5_8.r.r suffix1182 = some suffix1183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_0.l.r T3_9.l.l T4_3.r.l T5_8.r.r ([2495293257590164558] ++ tail) = some tail from by
      intro tail
      rfl) suffix1183
  | decide +kernel

theorem ok_root_9_3_8_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_0.l.r T3_9.l.l T4_3.r.r T5_8.r.l suffix1183 = some suffix1184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_0.l.r T3_9.l.l T4_3.r.r T5_8.r.l ([3440758350509934834] ++ tail) = some tail from by
      intro tail
      rfl) suffix1184
  | decide +kernel

theorem ok_root_9_3_8_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_0.l.r T3_9.l.l T4_3.r.r T5_8.r.r suffix1184 = some suffix1185 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_0.l.r T3_9.l.l T4_3.r.r T5_8.r.r ([2954396536569400050] ++ tail) = some tail from by
      intro tail
      rfl) suffix1185
  | decide +kernel

theorem ok_root_9_3_8_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_0.l.r T3_9.l.r T4_3.r.l T5_8.r.l suffix1185 = some suffix1186 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_0.l.r T3_9.l.r T4_3.r.l T5_8.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1186
  | decide +kernel

theorem ok_root_9_3_8_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_0.l.r T3_9.l.r T4_3.r.l T5_8.r.r suffix1186 = some suffix1187 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_0.l.r T3_9.l.r T4_3.r.l T5_8.r.r ([2882312254648065110] ++ tail) = some tail from by
      intro tail
      rfl) suffix1187
  | decide +kernel

theorem ok_root_9_3_8_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_0.l.r T3_9.l.r T4_3.r.r T5_8.r.l suffix1187 = some suffix1188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_0.l.r T3_9.l.r T4_3.r.r T5_8.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1188
  | decide +kernel

theorem ok_root_9_3_8_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_0.l.r T3_9.l.r T4_3.r.r T5_8.r.r suffix1188 = some suffix1189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_0.l.r T3_9.l.r T4_3.r.r T5_8.r.r ([3116499263313685282] ++ tail) = some tail from by
      intro tail
      rfl) suffix1189
  | decide +kernel

theorem ok_root_9_3_8_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_0.l.l T3_9.l.l T4_3.r.l T5_8.r.l suffix1189 = some suffix1222 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_0.l.l T3_9.l.l T4_3.r.l T5_8.r.l ([0, 3368700662703225450, 155, 3508312165202262410, 155, 3386714966941317818, 3215578309924879290, 1243, 1243, 3296643205861169762, 3044441858488744850, 3440758307979184506, 3251607321021868658, 17, 3125506463138134962, 1243, 1243, 111, 155, 3580369699295066450, 155, 3413736530521774794, 3197563894470114334, 3553348033004059106, 3395722149141838586, 111, 111, 111, 111, 3341679065098189482, 3080470475647048710, 3481290567580473794, 1243] ++ tail) = some tail from by
      intro tail
      rfl) suffix1222
  | decide +kernel

theorem ok_root_9_3_8_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_0.l.l T3_9.l.l T4_3.r.l T5_8.r.r suffix1222 = some suffix1255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_0.l.l T3_9.l.l T4_3.r.l T5_8.r.r ([0, 155, 155, 155, 155, 2882312186548518254, 2198222491363581686, 155, 155, 2504177312145833286, 155, 155, 155, 2738197212852206966, 1964018035912384334, 1243, 2297082098081103454, 155, 155, 155, 155, 2657536525004184926, 1892513857688051414, 155, 155, 155, 155, 155, 155, 2531128387242565182, 1559089696301211646, 2873305081548471518, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix1255
  | decide +kernel

theorem ok_root_9_3_8_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_0.l.l T3_9.l.l T4_3.r.r T5_8.r.l suffix1255 = some suffix1288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_0.l.l T3_9.l.l T4_3.r.r T5_8.r.l ([0, 3652427275935369378, 155, 783, 155, 1243, 1243, 783, 783, 3589377018339666058, 155, 227, 783, 1243, 1243, 1243, 783, 3769520780532115498, 155, 783, 155, 1243, 1243, 783, 783, 227, 155, 227, 155, 1243, 1243, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix1288
  | decide +kernel

theorem ok_root_9_3_8_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_0.l.l T3_9.l.l T4_3.r.r T5_8.r.r suffix1288 = some suffix1321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_0.l.l T3_9.l.l T4_3.r.r T5_8.r.r ([0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 1243, 155, 783, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix1321
  | decide +kernel

theorem ok_root_9_3_8_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_0.l.l T3_9.l.r T4_3.r.l T5_8.r.l suffix1321 = some suffix1322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_0.l.l T3_9.l.r T4_3.r.l T5_8.r.l ([3395722166363634386] ++ tail) = some tail from by
      intro tail
      rfl) suffix1322
  | decide +kernel

theorem ok_root_9_3_8_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_0.l.l T3_9.l.r T4_3.r.l T5_8.r.r suffix1322 = some suffix1323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_0.l.l T3_9.l.r T4_3.r.l T5_8.r.r ([2819472700639026446] ++ tail) = some tail from by
      intro tail
      rfl) suffix1323
  | decide +kernel

theorem ok_root_9_3_8_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_0.l.l T3_9.l.r T4_3.r.r T5_8.r.l suffix1323 = some suffix1324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_0.l.l T3_9.l.r T4_3.r.r T5_8.r.l ([3562355180669032850] ++ tail) = some tail from by
      intro tail
      rfl) suffix1324
  | decide +kernel

theorem ok_root_9_3_8_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_0.l.l T3_9.l.r T4_3.r.r T5_8.r.r suffix1324 = some suffix1357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_0.l.l T3_9.l.r T4_3.r.r T5_8.r.r ([0, 1243, 1243, 783, 783, 1243, 1243, 1243, 1243, 1243, 1243, 783, 783, 1243, 1243, 1243, 1243, 1243, 1243, 783, 783, 1243, 1243, 1243, 1243, 1243, 1243, 783, 783, 1243, 1243, 1243, 1243] ++ tail) = some tail from by
      intro tail
      rfl) suffix1357
  | decide +kernel

theorem ok_root_9_3_8_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_0.l.r T3_9.l.l T4_3.r.l T5_8.r.l suffix1357 = some suffix1382 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_0.l.r T3_9.l.l T4_3.r.l T5_8.r.l ([0, 13, 13, 3386715249638222194, 3161535517109324402, 3035434616343002034, 17, 1243, 13, 13, 111, 111, 111, 111, 111, 2972384264651881474, 3422743901030599082, 3197564125677755082, 111, 111, 111, 111, 13, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix1382
  | decide +kernel

theorem ok_root_9_3_8_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_0.l.r T3_9.l.l T4_3.r.l T5_8.r.r suffix1382 = some suffix1411 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_0.l.r T3_9.l.l T4_3.r.l T5_8.r.r ([0, 13, 1532270605076065814, 2657378863810989002, 1838365846005157142, 2585145348490673502, 1802125943402962598, 2855290871397399614, 2108203592162766262, 13, 13, 2720314909502188558, 1982313908456041782, 2099249169591934286, 1059687313368592134, 2468368417033563150, 155, 2360097308685016574, 1370035466007003062, 2711184565447883990, 1712124319574605478, 13, 13, 2333471534080469922, 1388450085613735198, 2225200425702636902, 21, 2540294069801839702, 1622263432828227038] ++ tail) = some tail from by
      intro tail
      rfl) suffix1411
  | decide +kernel

theorem ok_root_9_3_8_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_0.l.r T3_9.l.l T4_3.r.r T5_8.r.l suffix1411 = some suffix1443 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_0.l.r T3_9.l.l T4_3.r.r T5_8.r.l ([0, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix1443
  | decide +kernel

theorem ok_root_9_3_8_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_0.l.r T3_9.l.l T4_3.r.r T5_8.r.r suffix1443 = some suffix1476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_0.l.r T3_9.l.l T4_3.r.r T5_8.r.r ([0, 2981488503283124882, 155, 227, 155, 1243, 2423297236270353582, 227, 783, 227, 2054600200284179346, 227, 2369746620916386378, 227, 2270412343070084158, 227, 227, 155, 155, 155, 155, 227, 2081234770898079070, 227, 155, 227, 1712603705442020298, 227, 227, 227, 227, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix1476
  | decide +kernel

theorem ok_root_9_3_8_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_0.l.r T3_9.l.r T4_3.r.l T5_8.r.l suffix1476 = some suffix1477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_0.l.r T3_9.l.r T4_3.r.l T5_8.r.l ([3260614314646313602] ++ tail) = some tail from by
      intro tail
      rfl) suffix1477
  | decide +kernel

theorem ok_root_9_3_8_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_0.l.r T3_9.l.r T4_3.r.l T5_8.r.r suffix1477 = some suffix1478 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_0.l.r T3_9.l.r T4_3.r.l T5_8.r.r ([2522024533834464662] ++ tail) = some tail from by
      intro tail
      rfl) suffix1478
  | decide +kernel

theorem ok_root_9_3_8_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_0.l.r T3_9.l.r T4_3.r.r T5_8.r.l suffix1478 = some suffix1479 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_0.l.r T3_9.l.r T4_3.r.r T5_8.r.l ([3458772552104700218] ++ tail) = some tail from by
      intro tail
      rfl) suffix1479
  | decide +kernel

theorem ok_root_9_3_8_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_0.l.r T3_9.l.r T4_3.r.r T5_8.r.r suffix1479 = some suffix1511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_0.l.r T3_9.l.r T4_3.r.r T5_8.r.r ([0, 1243, 1243, 1243, 1243, 1243, 1243, 1243, 1243, 1243, 1243, 227, 1243, 1243, 1243, 1243, 1243, 1243, 227, 783, 1243, 1243, 1243, 1243, 227, 1243, 227, 227, 1243, 1243, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix1511
  | decide +kernel

theorem ok_root_9_3_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_9.l.v).add T4_3.r.v).add T5_8.r.v) T1_0.r T2_0.l T3_9.l T4_3.r T5_8.r suffix1172 = some suffix1511 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_0.l T3_9.l T4_3.r T5_8.r suffix1173 = some suffix1511
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1189)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1181)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1177)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1175)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1174)
            · exact ok_root_9_3_8_b19_b0
            · exact ok_root_9_3_8_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1176)
            · exact ok_root_9_3_8_b19_b2
            · exact ok_root_9_3_8_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1179)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1178)
            · exact ok_root_9_3_8_b19_b4
            · exact ok_root_9_3_8_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1180)
            · exact ok_root_9_3_8_b19_b6
            · exact ok_root_9_3_8_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1185)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1183)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1182)
            · exact ok_root_9_3_8_b19_b8
            · exact ok_root_9_3_8_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1184)
            · exact ok_root_9_3_8_b19_b10
            · exact ok_root_9_3_8_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1187)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1186)
            · exact ok_root_9_3_8_b19_b12
            · exact ok_root_9_3_8_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1188)
            · exact ok_root_9_3_8_b19_b14
            · exact ok_root_9_3_8_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1357)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1321)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1255)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1222)
            · exact ok_root_9_3_8_b19_b16
            · exact ok_root_9_3_8_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1288)
            · exact ok_root_9_3_8_b19_b18
            · exact ok_root_9_3_8_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1323)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1322)
            · exact ok_root_9_3_8_b19_b20
            · exact ok_root_9_3_8_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1324)
            · exact ok_root_9_3_8_b19_b22
            · exact ok_root_9_3_8_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1476)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1411)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1382)
            · exact ok_root_9_3_8_b19_b24
            · exact ok_root_9_3_8_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1443)
            · exact ok_root_9_3_8_b19_b26
            · exact ok_root_9_3_8_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1478)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1477)
            · exact ok_root_9_3_8_b19_b28
            · exact ok_root_9_3_8_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1479)
            · exact ok_root_9_3_8_b19_b30
            · exact ok_root_9_3_8_b19_b31

theorem ok_root_9_3_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_9.r.v).add T4_3.l.v).add T5_8.l.v) T1_0.r T2_0.l T3_9.r T4_3.l T5_8.l suffix1511 = some suffix1511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_9.r.v).add T4_3.l.v).add T5_8.l.v) T1_0.r T2_0.l T3_9.r T4_3.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1511
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_00
