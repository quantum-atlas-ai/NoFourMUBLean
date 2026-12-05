import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_00.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_3_6 : run_root_2_3 T5_6 suffix748 = some suffix748 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix748
  | decide +kernel

theorem ok_root_2_3_7 : run_root_2_3 T5_7 suffix748 = some suffix748 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix748
  | decide +kernel

theorem ok_root_2_3_8 : run_root_2_3 T5_8 suffix748 = some suffix748 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix748
  | decide +kernel

theorem ok_root_2_3_9 : run_root_2_3 T5_9 suffix748 = some suffix748 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix748
  | decide +kernel

theorem ok_root_2_3_10 : run_root_2_3 T5_10 suffix748 = some suffix748 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix748
  | decide +kernel

theorem ok_root_2_3_11 : run_root_2_3 T5_11 suffix748 = some suffix748 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix748
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix44 = some suffix748 := by
  have h12 : allH [] run_root_2_3 suffix748 = some suffix748 := rfl
  have h11 := prepend (f := run_root_2_3) ok_root_2_3_11 h12
  have h10 := prepend (f := run_root_2_3) ok_root_2_3_10 h11
  have h9 := prepend (f := run_root_2_3) ok_root_2_3_9 h10
  have h8 := prepend (f := run_root_2_3) ok_root_2_3_8 h9
  have h7 := prepend (f := run_root_2_3) ok_root_2_3_7 h8
  have h6 := prepend (f := run_root_2_3) ok_root_2_3_6 h7
  have h5 := prepend (f := run_root_2_3) ok_root_2_3_5 h6
  have h4 := prepend (f := run_root_2_3) ok_root_2_3_4 h5
  have h3 := prepend (f := run_root_2_3) ok_root_2_3_3 h4
  have h2 := prepend (f := run_root_2_3) ok_root_2_3_2 h3
  have h1 := prepend (f := run_root_2_3) ok_root_2_3_1 h2
  have h0 := prepend (f := run_root_2_3) ok_root_2_3_0 h1
  exact h0

noncomputable def run_root_2_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_0.v).add T3_2.v).add T4_4.v).add v.v) T1_6 T2_0 T3_2 T4_4 v

theorem ok_root_2_4_0 : run_root_2_4 T5_0 suffix748 = some suffix748 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix748
  | decide +kernel

theorem ok_root_2_4_1 : run_root_2_4 T5_1 suffix748 = some suffix748 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix748
  | decide +kernel

theorem ok_root_2_4_2 : run_root_2_4 T5_2 suffix748 = some suffix866 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_2 ([0, 358706996339285630, 251440724751543502, 2317682704826506790, 0, 710491872425942910, 8159710906629758, 8607457602240038, 1686810793867222462, 592867393429053350, 1669200461871193422, 656400809310822062, 1061215057251147494, 7830570155933598, 8212556422807310, 1435729097552579546, 162125273349565442, 1107441313317259682, 1966437487815433526, 0, 163, 163, 163, 8967788170018406, 163, 163, 771, 771, 163, 163, 8862106623590366, 8643087858625982, 163, 163, 771, 771, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 2092986362680089370, 0, 1327809832556346354, 702284473065049118, 1143417334146517730, 771, 851, 1786816475144035250, 1282835408992459754, 666158919215414606, 36024647263907158, 771, 8853567943622446, 1161238219128691982, 486182059871239518, 771, 1481222490177824866, 2003200242561402994, 1724249744321964034, 771, 771, 771, 1913251395349850170, 771, 774561968804514274, 1184116856074471722, 771, 771, 771, 771, 530945377026604606, 8581583474658486, 1079729789830438710, 0, 163, 163, 8607672048508646, 8458751805173094, 163, 163, 771, 8265418339729062, 8116322216512894, 88961033649455102, 7940598016462462, 8273922923872198, 8204051587239438, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 8678482097654830, 163, 163, 771, 771, 1363785852958276846, 153118186069470478, 1017413302064347866, 8423279921463150] ++ tail) = some tail from by
      intro tail
      rfl) suffix866
  | decide +kernel

theorem ok_root_2_4_3 : run_root_2_4 T5_3 suffix866 = some suffix1050 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_3 ([0, 7505964581800898, 21, 7593737028143914, 7957837840599650, 21, 0, 8046125061712998, 21, 21, 7707982369705478, 7796397430934522, 8089934490602854, 8002642393566090, 7857481289788694, 21, 8063751842000054, 21, 8722788175948322, 8538911000697146, 261204962647394586, 8846079197223050, 0, 163, 463, 463, 463, 163, 463, 463, 463, 163, 463, 463, 463, 163, 463, 463, 463, 163, 163, 163, 463, 163, 163, 163, 355, 163, 163, 163, 463, 163, 163, 163, 463, 0, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 355, 463, 463, 463, 355, 355, 355, 463, 463, 463, 463, 463, 463, 463, 463, 463, 0, 463, 463, 495391602980342522, 463, 463, 463, 463, 463, 8792706836753422, 463, 90068082753366978, 463, 463, 463, 8994527970225350, 463, 463, 463, 1310323198518486922, 463, 463, 463, 1472364824366286722, 463, 459363346176026970, 463, 729578937623423202, 463, 771, 463, 774614942612678930, 463, 0, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 8371373859244842, 21, 8292561016212402, 8257951210003058, 8696443189930730, 8486160572598738, 0, 21, 21, 21, 21, 728464704388208714, 21, 197646681208821666, 21, 296312645617056162, 21, 0, 8432321335008526, 21, 801636540716492850, 270212921499297618, 99075573772667466, 8696743385196906, 0, 8864418007504634, 0, 8169510236662778, 8152355395480322, 8424090572721010, 21, 7976725592885826] ++ tail) = some tail from by
      intro tail
      rfl) suffix1050
  | decide +kernel

theorem ok_root_2_4_4 : run_root_2_4 T5_4 suffix1050 = some suffix1052 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_4 ([0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1052
  | decide +kernel

theorem ok_root_2_4_5 : run_root_2_4 T5_5 suffix1052 = some suffix1052 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1052
  | decide +kernel

theorem ok_root_2_4_6 : run_root_2_4 T5_6 suffix1052 = some suffix1052 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1052
  | decide +kernel

theorem ok_root_2_4_7 : run_root_2_4 T5_7 suffix1052 = some suffix1052 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1052
  | decide +kernel

theorem ok_root_2_4_8 : run_root_2_4 T5_8 suffix1052 = some suffix1052 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1052
  | decide +kernel

theorem ok_root_2_4_9 : run_root_2_4 T5_9 suffix1052 = some suffix1052 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1052
  | decide +kernel

theorem ok_root_2_4_10 : run_root_2_4 T5_10 suffix1052 = some suffix1052 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1052
  | decide +kernel

theorem ok_root_2_4_11 : run_root_2_4 T5_11 suffix1052 = some suffix1052 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1052
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix748 = some suffix1052 := by
  have h12 : allH [] run_root_2_4 suffix1052 = some suffix1052 := rfl
  have h11 := prepend (f := run_root_2_4) ok_root_2_4_11 h12
  have h10 := prepend (f := run_root_2_4) ok_root_2_4_10 h11
  have h9 := prepend (f := run_root_2_4) ok_root_2_4_9 h10
  have h8 := prepend (f := run_root_2_4) ok_root_2_4_8 h9
  have h7 := prepend (f := run_root_2_4) ok_root_2_4_7 h8
  have h6 := prepend (f := run_root_2_4) ok_root_2_4_6 h7
  have h5 := prepend (f := run_root_2_4) ok_root_2_4_5 h6
  have h4 := prepend (f := run_root_2_4) ok_root_2_4_4 h5
  have h3 := prepend (f := run_root_2_4) ok_root_2_4_3 h4
  have h2 := prepend (f := run_root_2_4) ok_root_2_4_2 h3
  have h1 := prepend (f := run_root_2_4) ok_root_2_4_1 h2
  have h0 := prepend (f := run_root_2_4) ok_root_2_4_0 h1
  exact h0

theorem ok_root_2_5 : run_root_2 T4_5 suffix1052 = some suffix1054 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1054
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix1054 = some suffix1054 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1054
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix1054 = some suffix1054 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1054
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix1054 = some suffix1054 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1054
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix1054 = some suffix1056 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([3592397588814540806, 4356883376670511646] ++ tail) = some tail from by
      intro tail
      rfl) suffix1056
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix1056 = some suffix1056 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1056
  | decide +kernel

theorem ok_root_2_11 : run_root_2 T4_11 suffix1056 = some suffix1056 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1056
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix32 = some suffix1056 := by
  have h12 : allH [] run_root_2 suffix1056 = some suffix1056 := rfl
  have h11 := prepend (f := run_root_2) ok_root_2_11 h12
  have h10 := prepend (f := run_root_2) ok_root_2_10 h11
  have h9 := prepend (f := run_root_2) ok_root_2_9 h10
  have h8 := prepend (f := run_root_2) ok_root_2_8 h9
  have h7 := prepend (f := run_root_2) ok_root_2_7 h8
  have h6 := prepend (f := run_root_2) ok_root_2_6 h7
  have h5 := prepend (f := run_root_2) ok_root_2_5 h6
  have h4 := prepend (f := run_root_2) ok_root_2_4 h5
  have h3 := prepend (f := run_root_2) ok_root_2_3 h4
  have h2 := prepend (f := run_root_2) ok_root_2_2 h3
  have h1 := prepend (f := run_root_2) ok_root_2_1 h2
  have h0 := prepend (f := run_root_2) ok_root_2_0 h1
  exact h0

noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_0.v).add T3_3.v).add v.v) T1_6 T2_0 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix1056 = some suffix1056 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1056
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix1056 = some suffix1056 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1056
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix1056 = some suffix1058 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([3108647398600088678, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1058
  | decide +kernel

noncomputable def run_root_3_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_0.v).add T3_3.v).add T4_3.v).add v.v) T1_6 T2_0 T3_3 T4_3 v

theorem ok_root_3_3_0 : run_root_3_3 T5_0 suffix1058 = some suffix1059 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_0 ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1059
  | decide +kernel

theorem ok_root_3_3_1 : run_root_3_3 T5_1 suffix1059 = some suffix1062 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_1 ([0, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1062
  | decide +kernel

theorem ok_root_3_3_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_0.l T3_3.l T4_3.l T5_2.l suffix1063 = some suffix1063 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_0.l T3_3.l T4_3.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1063
  | decide +kernel

theorem ok_root_3_3_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_0.l T3_3.l T4_3.l T5_2.r suffix1063 = some suffix1063 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_0.l T3_3.l T4_3.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1063
  | decide +kernel

theorem ok_root_3_3_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_0.l T3_3.l T4_3.r T5_2.l suffix1063 = some suffix1064 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_0.l T3_3.l T4_3.r T5_2.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1064
  | decide +kernel

theorem ok_root_3_3_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_0.l T3_3.l T4_3.r T5_2.r suffix1064 = some suffix1065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_0.l T3_3.l T4_3.r T5_2.r ([2055227650506497294] ++ tail) = some tail from by
      intro tail
      rfl) suffix1065
  | decide +kernel

theorem ok_root_3_3_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_0.l T3_3.r T4_3.l T5_2.l suffix1065 = some suffix1065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_0.l T3_3.r T4_3.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1065
  | decide +kernel

theorem ok_root_3_3_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_0.l T3_3.r T4_3.l T5_2.r suffix1065 = some suffix1065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_0.l T3_3.r T4_3.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1065
  | decide +kernel

theorem ok_root_3_3_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_0.l T3_3.r T4_3.r T5_2.l suffix1065 = some suffix1065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_0.l T3_3.r T4_3.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1065
  | decide +kernel

theorem ok_root_3_3_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_0.l T3_3.r T4_3.r T5_2.r suffix1065 = some suffix1066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_0.l T3_3.r T4_3.r T5_2.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1066
  | decide +kernel

theorem ok_root_3_3_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_0.r T3_3.l T4_3.l T5_2.l suffix1066 = some suffix1066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_0.r T3_3.l T4_3.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1066
  | decide +kernel

theorem ok_root_3_3_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.l.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_0.r T3_3.l T4_3.l T5_2.r suffix1066 = some suffix1066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.l.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_0.r T3_3.l T4_3.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1066
  | decide +kernel

theorem ok_root_3_3_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_0.r T3_3.l T4_3.r T5_2.l suffix1066 = some suffix1066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_0.r T3_3.l T4_3.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1066
  | decide +kernel

theorem ok_root_3_3_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.l.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_0.r T3_3.l T4_3.r T5_2.r suffix1066 = some suffix1066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.l.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_0.r T3_3.l T4_3.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1066
  | decide +kernel

theorem ok_root_3_3_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.r.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_0.r T3_3.r T4_3.l T5_2.l suffix1066 = some suffix1066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.r.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_0.r T3_3.r T4_3.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1066
  | decide +kernel

theorem ok_root_3_3_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.r.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_0.r T3_3.r T4_3.l T5_2.r suffix1066 = some suffix1066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.r.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_0.r T3_3.r T4_3.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1066
  | decide +kernel

theorem ok_root_3_3_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.r.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_0.r T3_3.r T4_3.r T5_2.l suffix1066 = some suffix1066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.r.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_0.r T3_3.r T4_3.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1066
  | decide +kernel

theorem ok_root_3_3_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.r.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_0.r T3_3.r T4_3.r T5_2.r suffix1066 = some suffix1066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.r.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_0.r T3_3.r T4_3.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1066
  | decide +kernel

theorem ok_root_3_3_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.r T2_0.l T3_3.l T4_3.l T5_2.l suffix1066 = some suffix1067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.r T2_0.l T3_3.l T4_3.l T5_2.l ([2981970525187743294] ++ tail) = some tail from by
      intro tail
      rfl) suffix1067
  | decide +kernel

theorem ok_root_3_3_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_2.r.v) T1_6.r T2_0.l T3_3.l T4_3.l T5_2.r suffix1067 = some suffix1077 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_2.r.v) T1_6.r T2_0.l T3_3.l T4_3.l T5_2.r ([0, 2549695853472259694, 2162114280240152574, 2900326052247568046, 2846432210347630358, 2513017033370304406, 3188556192771292614, 3017419762709462374, 2297547153641316342, 1748337276125839358] ++ tail) = some tail from by
      intro tail
      rfl) suffix1077
  | decide +kernel

theorem ok_root_3_3_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.r T2_0.l T3_3.l T4_3.r T5_2.l suffix1077 = some suffix1092 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.r T2_0.l T3_3.l T4_3.r T5_2.l ([0, 5, 5, 5, 5, 5, 2811308530965945662, 5, 2766672361972309182, 5, 5, 2487379133898694070, 2442720983262436678, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1092
  | decide +kernel

theorem ok_root_3_3_2_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.l T3_3.l.l T4_3.r.l T5_2.r.l suffix1093 = some suffix1094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.l T3_3.l.l T4_3.r.l T5_2.r.l ([2415027343069289934] ++ tail) = some tail from by
      intro tail
      rfl) suffix1094
  | decide +kernel

theorem ok_root_3_3_2_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.l T3_3.l.l T4_3.r.l T5_2.r.r suffix1094 = some suffix1095 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.l T3_3.l.l T4_3.r.l T5_2.r.r ([1973446520648769430] ++ tail) = some tail from by
      intro tail
      rfl) suffix1095
  | decide +kernel

theorem ok_root_3_3_2_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.l T3_3.l.l T4_3.r.r T5_2.r.l suffix1095 = some suffix1096 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.l T3_3.l.l T4_3.r.r T5_2.r.l ([2316339251152690510] ++ tail) = some tail from by
      intro tail
      rfl) suffix1096
  | decide +kernel

theorem ok_root_3_3_2_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.l T3_3.l.l T4_3.r.r T5_2.r.r suffix1096 = some suffix1097 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.l T3_3.l.l T4_3.r.r T5_2.r.r ([1838905386233503382] ++ tail) = some tail from by
      intro tail
      rfl) suffix1097
  | decide +kernel

theorem ok_root_3_3_2_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.l T3_3.l.r T4_3.r.l T5_2.r.l suffix1097 = some suffix1098 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.l T3_3.l.r T4_3.r.l T5_2.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1098
  | decide +kernel

theorem ok_root_3_3_2_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.l T3_3.l.r T4_3.r.l T5_2.r.r suffix1098 = some suffix1099 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.l T3_3.l.r T4_3.r.l T5_2.r.r ([2648599342406966798] ++ tail) = some tail from by
      intro tail
      rfl) suffix1099
  | decide +kernel

theorem ok_root_3_3_2_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.l T3_3.l.r T4_3.r.r T5_2.r.l suffix1099 = some suffix1100 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.l T3_3.l.r T4_3.r.r T5_2.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1100
  | decide +kernel

theorem ok_root_3_3_2_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.l T3_3.l.r T4_3.r.r T5_2.r.r suffix1100 = some suffix1101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.l T3_3.l.r T4_3.r.r T5_2.r.r ([2477937240815181166] ++ tail) = some tail from by
      intro tail
      rfl) suffix1101
  | decide +kernel

theorem ok_root_3_3_2_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.r T3_3.l.l T4_3.r.l T5_2.r.l suffix1101 = some suffix1102 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.r T3_3.l.l T4_3.r.l T5_2.r.l ([1974074767350701678] ++ tail) = some tail from by
      intro tail
      rfl) suffix1102
  | decide +kernel

theorem ok_root_3_3_2_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.r T3_3.l.l T4_3.r.l T5_2.r.r suffix1102 = some suffix1103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.r T3_3.l.l T4_3.r.l T5_2.r.r ([1244597768547483646] ++ tail) = some tail from by
      intro tail
      rfl) suffix1103
  | decide +kernel

theorem ok_root_3_3_2_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.r T3_3.l.l T4_3.r.r T5_2.r.l suffix1103 = some suffix1104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.r T3_3.l.l T4_3.r.r T5_2.r.l ([1875364676632583670] ++ tail) = some tail from by
      intro tail
      rfl) suffix1104
  | decide +kernel

theorem ok_root_3_3_2_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.r T3_3.l.l T4_3.r.r T5_2.r.r suffix1104 = some suffix1105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.r T3_3.l.l T4_3.r.r T5_2.r.r ([1006346419713376254] ++ tail) = some tail from by
      intro tail
      rfl) suffix1105
  | decide +kernel

theorem ok_root_3_3_2_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.r T3_3.l.r T4_3.r.l T5_2.r.l suffix1105 = some suffix1106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.r T3_3.l.r T4_3.r.l T5_2.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1106
  | decide +kernel

theorem ok_root_3_3_2_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.r T3_3.l.r T4_3.r.l T5_2.r.r suffix1106 = some suffix1107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.r T3_3.l.r T4_3.r.l T5_2.r.r ([2126656791625342694] ++ tail) = some tail from by
      intro tail
      rfl) suffix1107
  | decide +kernel

theorem ok_root_3_3_2_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.r T3_3.l.r T4_3.r.r T5_2.r.l suffix1107 = some suffix1108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.r T3_3.l.r T4_3.r.r T5_2.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1108
  | decide +kernel

theorem ok_root_3_3_2_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.r T3_3.l.r T4_3.r.r T5_2.r.r suffix1108 = some suffix1109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.r T3_3.l.r T4_3.r.r T5_2.r.r ([1955981470174551622] ++ tail) = some tail from by
      intro tail
      rfl) suffix1109
  | decide +kernel

theorem ok_root_3_3_2_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.l T3_3.l.l T4_3.r.l T5_2.r.l suffix1109 = some suffix1142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.l T3_3.l.l T4_3.r.l T5_2.r.l ([0, 163, 163, 163, 163, 2882953223855938886, 2855703202391662014, 2811132918276037894, 2765912435855465830, 2387988178830106142, 163, 163, 163, 5, 2567701515984707142, 5, 2486917940121705966, 163, 163, 163, 163, 3071902115271023910, 3107588229533015470, 3000116951138704598, 163, 163, 163, 163, 163, 2819920404036984222, 2774594510112431694, 2748135239904664910, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix1142
  | decide +kernel

theorem ok_root_3_3_2_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.l T3_3.l.l T4_3.r.l T5_2.r.r suffix1142 = some suffix1175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.l T3_3.l.l T4_3.r.l T5_2.r.r ([0, 163, 163, 163, 163, 2792301431728643750, 2576067497233391318, 2684592937865584166, 2504009869154082710, 163, 1496162300146221054, 163, 163, 2396283740138512238, 2071981092587855870, 2297573640864014054, 1946152724517322750, 163, 163, 163, 163, 2999405424547323278, 2810254643212205390, 163, 163, 163, 163, 163, 163, 2639117694758125422, 2323954161903468358, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix1175
  | decide +kernel

theorem ok_root_3_3_2_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.l T3_3.l.l T4_3.r.r T5_2.r.l suffix1175 = some suffix1208 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.l T3_3.l.l T4_3.r.r T5_2.r.l ([0, 163, 163, 163, 163, 771, 771, 771, 771, 163, 163, 771, 163, 5, 771, 771, 771, 163, 163, 163, 163, 771, 163, 771, 163, 163, 163, 163, 163, 771, 163, 771, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix1208
  | decide +kernel

theorem ok_root_3_3_2_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.l T3_3.l.l T4_3.r.r T5_2.r.r suffix1208 = some suffix1241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.l T3_3.l.l T4_3.r.r T5_2.r.r ([0, 163, 163, 163, 163, 163, 2405387619224526566, 771, 771, 163, 163, 163, 163, 2216842777193356910, 1811343493948284926, 771, 771, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix1241
  | decide +kernel

theorem ok_root_3_3_2_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.l T3_3.l.r T4_3.r.l T5_2.r.l suffix1241 = some suffix1242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.l T3_3.l.r T4_3.r.l T5_2.r.l ([3062886128496418118] ++ tail) = some tail from by
      intro tail
      rfl) suffix1242
  | decide +kernel

theorem ok_root_3_3_2_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.l T3_3.l.r T4_3.r.l T5_2.r.r suffix1242 = some suffix1243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.l T3_3.l.r T4_3.r.l T5_2.r.r ([3017419737308274158] ++ tail) = some tail from by
      intro tail
      rfl) suffix1243
  | decide +kernel

theorem ok_root_3_3_2_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.l T3_3.l.r T4_3.r.r T5_2.r.l suffix1243 = some suffix1244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.l T3_3.l.r T4_3.r.r T5_2.r.l ([2946258387672767654] ++ tail) = some tail from by
      intro tail
      rfl) suffix1244
  | decide +kernel

theorem ok_root_3_3_2_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.l T3_3.l.r T4_3.r.r T5_2.r.r suffix1244 = some suffix1277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.l T3_3.l.r T4_3.r.r T5_2.r.r ([0, 2864807072879353158, 2792406916234485278, 771, 851, 3062745622902742270, 3035434144642432382, 2981944497757232310, 2954641789891386678, 2558817350480567766, 2351388404144414462, 771, 2261694287332777590, 5, 2720419673735700030, 5, 2612667250913582550, 771, 3098484607868583126, 771, 771, 3350685805285801110, 3233592476497837094, 771, 3296642759913577550, 771, 2684153734082100998, 771, 771, 3080689704140545342, 2990398268359556486, 771, 771] ++ tail) = some tail from by
      intro tail
      rfl) suffix1277
  | decide +kernel

theorem ok_root_3_3_2_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.r T3_3.l.l T4_3.r.l T5_2.r.l suffix1277 = some suffix1302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.r T3_3.l.l T4_3.r.l T5_2.r.l ([0, 1, 1, 2055165751488159310, 1766891669539528502, 2270692638912945870, 5, 2189904656421887606, 1, 1, 2225933333198544558, 1955555065586524142, 2172180108276670030, 163, 2558922714626661910, 2423586413665591030, 2487133143878868422, 2333857133948313222, 1, 1, 1, 1460822790851575806, 1, 1307, 1973828639829008166] ++ tail) = some tail from by
      intro tail
      rfl) suffix1302
  | decide +kernel

theorem ok_root_3_3_2_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.r T3_3.l.l T4_3.r.l T5_2.r.r suffix1302 = some suffix1331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.r T3_3.l.l T4_3.r.l T5_2.r.r ([0, 1, 1068825930414088190, 163, 906986340305649662, 1973297192974229502, 1604169500755345406, 1874534351534825390, 1460322336103686142, 1, 1, 1478564978335285246, 1059941636362625022, 163, 1122711053526044670, 163, 163, 2153186262960504830, 1748012301602873342, 2018385819894562814, 1577191883372412926, 1, 1, 1051180294247849982, 529035823498334206, 1730349111955554302, 9, 1577521101976879102, 1113870662735085566] ++ tail) = some tail from by
      intro tail
      rfl) suffix1331
  | decide +kernel

theorem ok_root_3_3_2_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.r T3_3.l.l T4_3.r.r T5_2.r.l suffix1331 = some suffix1363 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.r T3_3.l.l T4_3.r.r T5_2.r.l ([0, 5, 163, 771, 771, 5, 2118110687627583014, 5, 771, 5, 1344080752454672246, 1299317100245950246, 5, 5, 5, 5, 163, 163, 771, 163, 1307, 771, 771, 771, 1307, 1389107849581305766, 1776627914289192502, 771, 1307, 1307, 1307, 771] ++ tail) = some tail from by
      intro tail
      rfl) suffix1363
  | decide +kernel

theorem ok_root_3_3_2_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.r T3_3.l.l T4_3.r.r T5_2.r.r suffix1363 = some suffix1396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.r T3_3.l.l T4_3.r.r T5_2.r.r ([0, 163, 163, 163, 163, 1793790285143088950, 1316497135923175422, 771, 1172707064296955902, 880368620696551422, 385236870189916158, 745576922142154750, 205426784736124926, 1352736597321195518, 907109254082101246, 1289993713824571286, 754294416751378430, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 1433731030350667774, 907065393574305790, 771, 771] ++ tail) = some tail from by
      intro tail
      rfl) suffix1396
  | decide +kernel

theorem ok_root_3_3_2_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.r T3_3.l.r T4_3.r.l T5_2.r.l suffix1396 = some suffix1397 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.r T3_3.l.r T4_3.r.l T5_2.r.l ([2703011488653647302] ++ tail) = some tail from by
      intro tail
      rfl) suffix1397
  | decide +kernel

theorem ok_root_3_3_2_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.r T3_3.l.r T4_3.r.l T5_2.r.r suffix1397 = some suffix1398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.r T3_3.l.r T4_3.r.l T5_2.r.r ([2414350949364539342] ++ tail) = some tail from by
      intro tail
      rfl) suffix1398
  | decide +kernel

theorem ok_root_3_3_2_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.r T3_3.l.r T4_3.r.r T5_2.r.l suffix1398 = some suffix1399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.r T3_3.l.r T4_3.r.r T5_2.r.l ([2577354549782125886] ++ tail) = some tail from by
      intro tail
      rfl) suffix1399
  | decide +kernel

theorem ok_root_3_3_2_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.r T3_3.l.r T4_3.r.r T5_2.r.r suffix1399 = some suffix1431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.r T3_3.l.r T4_3.r.r T5_2.r.r ([0, 2234813255333715566, 1856344314464968686, 2154025264244334102, 1766636986359095142, 5, 2342416372081893110, 5, 2234663932096683654, 1883783172966063878, 1415462021532712958, 5, 1280644024868380670, 1928384290588991414, 5, 1820636231487201094, 2423735818532167286, 2054186296166965246, 771, 771, 2765719170749308374, 2603185646298210094, 771, 2477524249317744270, 1307, 1514374250507935742, 771, 1334608136954437630, 2432725459935436398, 2090197475305512958, 1307, 1955502507996225422] ++ tail) = some tail from by
      intro tail
      rfl) suffix1431
  | decide +kernel

theorem ok_root_3_3_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.l.v).add T4_3.r.v).add T5_2.r.v) T1_6.r T2_0.l T3_3.l T4_3.r T5_2.r suffix1092 = some suffix1431 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_0.l T3_3.l T4_3.r T5_2.r suffix1093 = some suffix1431
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1109)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1101)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1097)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1095)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1094)
            · exact ok_root_3_3_2_b19_b0
            · exact ok_root_3_3_2_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1096)
            · exact ok_root_3_3_2_b19_b2
            · exact ok_root_3_3_2_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1099)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1098)
            · exact ok_root_3_3_2_b19_b4
            · exact ok_root_3_3_2_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1100)
            · exact ok_root_3_3_2_b19_b6
            · exact ok_root_3_3_2_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1105)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1103)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1102)
            · exact ok_root_3_3_2_b19_b8
            · exact ok_root_3_3_2_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1104)
            · exact ok_root_3_3_2_b19_b10
            · exact ok_root_3_3_2_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1107)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1106)
            · exact ok_root_3_3_2_b19_b12
            · exact ok_root_3_3_2_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1108)
            · exact ok_root_3_3_2_b19_b14
            · exact ok_root_3_3_2_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1277)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1241)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1175)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1142)
            · exact ok_root_3_3_2_b19_b16
            · exact ok_root_3_3_2_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1208)
            · exact ok_root_3_3_2_b19_b18
            · exact ok_root_3_3_2_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1243)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1242)
            · exact ok_root_3_3_2_b19_b20
            · exact ok_root_3_3_2_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1244)
            · exact ok_root_3_3_2_b19_b22
            · exact ok_root_3_3_2_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1396)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1331)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1302)
            · exact ok_root_3_3_2_b19_b24
            · exact ok_root_3_3_2_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1363)
            · exact ok_root_3_3_2_b19_b26
            · exact ok_root_3_3_2_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1398)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1397)
            · exact ok_root_3_3_2_b19_b28
            · exact ok_root_3_3_2_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1399)
            · exact ok_root_3_3_2_b19_b30
            · exact ok_root_3_3_2_b19_b31

theorem ok_root_3_3_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_2.l.v) T1_6.r T2_0.l T3_3.r T4_3.l T5_2.l suffix1431 = some suffix1431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_2.l.v) T1_6.r T2_0.l T3_3.r T4_3.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1431
  | decide +kernel

theorem ok_root_3_3_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_2.r.v) T1_6.r T2_0.l T3_3.r T4_3.l T5_2.r suffix1431 = some suffix1432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_2.r.v) T1_6.r T2_0.l T3_3.r T4_3.l T5_2.r ([3341678502708665734] ++ tail) = some tail from by
      intro tail
      rfl) suffix1432
  | decide +kernel

theorem ok_root_3_3_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.r.v).add T4_3.r.v).add T5_2.l.v) T1_6.r T2_0.l T3_3.r T4_3.r T5_2.l suffix1432 = some suffix1433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.r.v).add T4_3.r.v).add T5_2.l.v) T1_6.r T2_0.l T3_3.r T4_3.r T5_2.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1433
  | decide +kernel

theorem ok_root_3_3_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.r.v).add T4_3.r.v).add T5_2.r.v) T1_6.r T2_0.l T3_3.r T4_3.r T5_2.r suffix1433 = some suffix1444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.r.v).add T4_3.r.v).add T5_2.r.v) T1_6.r T2_0.l T3_3.r T4_3.r T5_2.r ([0, 5, 5, 3251843858979364054, 3242599529899637966, 5, 3197774506974256326, 5, 2999537228738207270, 5, 2783909465290710382] ++ tail) = some tail from by
      intro tail
      rfl) suffix1444
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_00
