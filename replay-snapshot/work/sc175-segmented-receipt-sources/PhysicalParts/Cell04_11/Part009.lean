import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_11.Part008

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_8_10 : run_root_8_8 T5_10 suffix10091 = some suffix10095 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_10 ([0, 8045136926518702, 8124550435720630, 7975608901316254] ++ tail) = some tail from by
      intro tail
      rfl) suffix10095
  | decide +kernel

theorem ok_root_8_8_11 : run_root_8_8 T5_11 suffix10095 = some suffix10096 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_11 ([7723852427000706] ++ tail) = some tail from by
      intro tail
      rfl) suffix10096
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix7674 = some suffix10096 := by
  have h12 : allH [] run_root_8_8 suffix10096 = some suffix10096 := rfl
  have h11 := prepend (f := run_root_8_8) ok_root_8_8_11 h12
  have h10 := prepend (f := run_root_8_8) ok_root_8_8_10 h11
  have h9 := prepend (f := run_root_8_8) ok_root_8_8_9 h10
  have h8 := prepend (f := run_root_8_8) ok_root_8_8_8 h9
  have h7 := prepend (f := run_root_8_8) ok_root_8_8_7 h8
  have h6 := prepend (f := run_root_8_8) ok_root_8_8_6 h7
  have h5 := prepend (f := run_root_8_8) ok_root_8_8_5 h6
  have h4 := prepend (f := run_root_8_8) ok_root_8_8_4 h5
  have h3 := prepend (f := run_root_8_8) ok_root_8_8_3 h4
  have h2 := prepend (f := run_root_8_8) ok_root_8_8_2 h3
  have h1 := prepend (f := run_root_8_8) ok_root_8_8_1 h2
  have h0 := prepend (f := run_root_8_8) ok_root_8_8_0 h1
  exact h0

theorem ok_root_8_9 : run_root_8 T4_9 suffix10096 = some suffix10100 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([0, 0, 1227268865976471134, 6933520517373926] ++ tail) = some tail from by
      intro tail
      rfl) suffix10100
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix10100 = some suffix10100 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10100
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix10100 = some suffix10100 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10100
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix292 = some suffix10100 := by
  have h12 : allH [] run_root_8 suffix10100 = some suffix10100 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_11.v).add T3_9.v).add v.v) T1_4 T2_11 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix10100 = some suffix10103 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([0, 69404590869520382, 6661805881183486] ++ tail) = some tail from by
      intro tail
      rfl) suffix10103
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix10103 = some suffix10109 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([0, 0, 7453582951753762, 21, 6916953254004834, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix10109
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix10109 = some suffix10129 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([0, 198157009816987858, 8028859268606234, 0, 0, 359680849908826118, 0, 21, 7242549474052082, 8056080729188066, 21, 81063142608672462, 0, 21, 7040326416377114, 0, 621494002442274602, 738509786773655574, 7550332139038938, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix10129
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix10129 = some suffix10131 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_3 ([0, 2183584509525340166] ++ tail) = some tail from by
      intro tail
      rfl) suffix10131
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix10131 = some suffix10131 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10131
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix10131 = some suffix10131 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10131
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix10131 = some suffix10133 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix10133
  | decide +kernel

noncomputable def run_root_9_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_11.v).add T3_9.v).add T4_7.v).add v.v) T1_4 T2_11 T3_9 T4_7 v

theorem ok_root_9_7_0 : run_root_9_7 T5_0 suffix10133 = some suffix10133 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10133
  | decide +kernel

theorem ok_root_9_7_1 : run_root_9_7 T5_1 suffix10133 = some suffix10133 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10133
  | decide +kernel

theorem ok_root_9_7_2 : run_root_9_7 T5_2 suffix10133 = some suffix10133 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10133
  | decide +kernel

theorem ok_root_9_7_3 : run_root_9_7 T5_3 suffix10133 = some suffix10133 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10133
  | decide +kernel

theorem ok_root_9_7_4 : run_root_9_7 T5_4 suffix10133 = some suffix10133 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10133
  | decide +kernel

theorem ok_root_9_7_5 : run_root_9_7 T5_5 suffix10133 = some suffix10133 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10133
  | decide +kernel

theorem ok_root_9_7_6 : run_root_9_7 T5_6 suffix10133 = some suffix10133 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10133
  | decide +kernel

theorem ok_root_9_7_7 : run_root_9_7 T5_7 suffix10133 = some suffix10135 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_7 ([0, 4427046125048689970] ++ tail) = some tail from by
      intro tail
      rfl) suffix10135
  | decide +kernel

theorem ok_root_9_7_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_11.l T3_9.l T4_7.l T5_8.l suffix10136 = some suffix10136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_11.l T3_9.l T4_7.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10136
  | decide +kernel

theorem ok_root_9_7_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_11.l T3_9.l T4_7.l T5_8.r suffix10136 = some suffix10137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_11.l T3_9.l T4_7.l T5_8.r ([4230964732307374782] ++ tail) = some tail from by
      intro tail
      rfl) suffix10137
  | decide +kernel

theorem ok_root_9_7_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_11.l T3_9.l T4_7.r T5_8.l suffix10137 = some suffix10138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_11.l T3_9.l T4_7.r T5_8.l ([4237894038832285138] ++ tail) = some tail from by
      intro tail
      rfl) suffix10138
  | decide +kernel

theorem ok_root_9_7_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_11.l T3_9.l T4_7.r T5_8.r suffix10138 = some suffix10143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_11.l T3_9.l T4_7.r T5_8.r ([0, 4608085499642962670, 4608854140135522742, 4607444028870771802, 4608111690345218894] ++ tail) = some tail from by
      intro tail
      rfl) suffix10143
  | decide +kernel

theorem ok_root_9_7_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_11.l T3_9.r T4_7.l T5_8.l suffix10143 = some suffix10143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_11.l T3_9.r T4_7.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10143
  | decide +kernel

theorem ok_root_9_7_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_11.l T3_9.r T4_7.l T5_8.r suffix10143 = some suffix10143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_11.l T3_9.r T4_7.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10143
  | decide +kernel

theorem ok_root_9_7_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_11.l T3_9.r T4_7.r T5_8.l suffix10143 = some suffix10143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_11.l T3_9.r T4_7.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10143
  | decide +kernel

theorem ok_root_9_7_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_11.l T3_9.r T4_7.r T5_8.r suffix10143 = some suffix10143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_11.l T3_9.r T4_7.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10143
  | decide +kernel

theorem ok_root_9_7_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_11.r T3_9.l T4_7.l T5_8.l suffix10143 = some suffix10144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_11.r T3_9.l T4_7.l T5_8.l ([4140445860878278662] ++ tail) = some tail from by
      intro tail
      rfl) suffix10144
  | decide +kernel

theorem ok_root_9_7_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_11.r T3_9.l T4_7.l T5_8.r suffix10144 = some suffix10145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_11.r T3_9.l T4_7.l T5_8.r ([4024186658242510854] ++ tail) = some tail from by
      intro tail
      rfl) suffix10145
  | decide +kernel

theorem ok_root_9_7_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_11.r T3_9.l T4_7.r T5_8.l suffix10145 = some suffix10146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_11.r T3_9.l T4_7.r T5_8.l ([4607593725468664150] ++ tail) = some tail from by
      intro tail
      rfl) suffix10146
  | decide +kernel

theorem ok_root_9_7_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_11.r T3_9.l T4_7.r T5_8.r suffix10146 = some suffix10160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_11.r T3_9.l T4_7.r T5_8.r ([0, 4563581468909510662, 4257653490730033158, 4608371286557614366, 4555039728631873542, 4607795752098202238, 4608423942756122950, 4608599482649338454, 4428596745666445318, 4167994360826765318, 4608138713613254838, 4464669445711224838, 21, 4608863373787160678] ++ tail) = some tail from by
      intro tail
      rfl) suffix10160
  | decide +kernel

theorem ok_root_9_7_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_11.r T3_9.r T4_7.l T5_8.l suffix10160 = some suffix10160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_11.r T3_9.r T4_7.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10160
  | decide +kernel

theorem ok_root_9_7_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_11.r T3_9.r T4_7.l T5_8.r suffix10160 = some suffix10160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_11.r T3_9.r T4_7.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10160
  | decide +kernel

theorem ok_root_9_7_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_11.r T3_9.r T4_7.r T5_8.l suffix10160 = some suffix10160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_11.r T3_9.r T4_7.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10160
  | decide +kernel

theorem ok_root_9_7_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_11.r T3_9.r T4_7.r T5_8.r suffix10160 = some suffix10161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_11.r T3_9.r T4_7.r T5_8.r ([4608976949985919902] ++ tail) = some tail from by
      intro tail
      rfl) suffix10161
  | decide +kernel

theorem ok_root_9_7_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_11.l T3_9.l T4_7.l T5_8.l suffix10161 = some suffix10162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_11.l T3_9.l T4_7.l T5_8.l ([4220495470490818346] ++ tail) = some tail from by
      intro tail
      rfl) suffix10162
  | decide +kernel

theorem ok_root_9_7_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_11.l T3_9.l T4_7.l T5_8.r suffix10162 = some suffix10163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_11.l T3_9.l T4_7.l T5_8.r ([3807574183908005690] ++ tail) = some tail from by
      intro tail
      rfl) suffix10163
  | decide +kernel

theorem ok_root_9_7_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_11.l T3_9.l T4_7.r T5_8.l suffix10163 = some suffix10164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_11.l T3_9.l T4_7.r T5_8.l ([4012714521428179130] ++ tail) = some tail from by
      intro tail
      rfl) suffix10164
  | decide +kernel

theorem ok_root_9_7_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_11.l T3_9.l T4_7.r T5_8.r suffix10164 = some suffix10174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_11.l T3_9.l T4_7.r T5_8.r ([0, 4076361865880484186, 4607742667081373034, 4230464034036557082, 4499102800424916698, 4517714406025057914, 4085360698387863722, 3518957342303631626, 4084807111177935258, 3527274846826273370] ++ tail) = some tail from by
      intro tail
      rfl) suffix10174
  | decide +kernel

theorem ok_root_9_7_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_11.l T3_9.r T4_7.l T5_8.l suffix10174 = some suffix10174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_11.l T3_9.r T4_7.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10174
  | decide +kernel

theorem ok_root_9_7_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_11.l T3_9.r T4_7.l T5_8.r suffix10174 = some suffix10174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_11.l T3_9.r T4_7.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10174
  | decide +kernel

theorem ok_root_9_7_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_11.l T3_9.r T4_7.r T5_8.l suffix10174 = some suffix10174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_11.l T3_9.r T4_7.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10174
  | decide +kernel

theorem ok_root_9_7_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_11.l T3_9.r T4_7.r T5_8.r suffix10174 = some suffix10174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_11.l T3_9.r T4_7.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10174
  | decide +kernel

theorem ok_root_9_7_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_11.r T3_9.l T4_7.l T5_8.l suffix10174 = some suffix10179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_11.r T3_9.l T4_7.l T5_8.l ([0, 4607988983162831646, 4608389033387548870, 4607593520080254410, 4608041862867100430] ++ tail) = some tail from by
      intro tail
      rfl) suffix10179
  | decide +kernel

theorem ok_root_9_7_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_11.r T3_9.l T4_7.l T5_8.r suffix10179 = some suffix10189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_11.r T3_9.l T4_7.l T5_8.r ([0, 4608704967398171126, 4105233378899280422, 4465003143803076614, 4096481266082684966, 4158248612834997650, 3510846403940238810, 3952260731484275238, 4419843994114417190, 3520231620204061510] ++ tail) = some tail from by
      intro tail
      rfl) suffix10189
  | decide +kernel

theorem ok_root_9_7_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_11.r T3_9.l T4_7.r T5_8.l suffix10189 = some suffix10203 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_11.r T3_9.l T4_7.r T5_8.l ([0, 4607488121038455850, 4436052671452169602, 4607866198185288206, 4607382868096443222, 21, 4508110188666451634, 4147822484286920610, 4499103195092690202, 4607479470923875394, 4219880163918546482, 4427045618113021346, 4607751737783956746, 4607224495911810578] ++ tail) = some tail from by
      intro tail
      rfl) suffix10203
  | decide +kernel

theorem ok_root_9_7_8_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_9.l.l T4_7.r.l T5_8.r.l suffix10204 = some suffix10205 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_9.l.l T4_7.r.l T5_8.r.l ([4608085568404218670] ++ tail) = some tail from by
      intro tail
      rfl) suffix10205
  | decide +kernel

theorem ok_root_9_7_8_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_9.l.l T4_7.r.l T5_8.r.r suffix10205 = some suffix10206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_9.l.l T4_7.r.l T5_8.r.r ([4590936412942655966] ++ tail) = some tail from by
      intro tail
      rfl) suffix10206
  | decide +kernel

theorem ok_root_9_7_8_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_9.l.l T4_7.r.r T5_8.r.l suffix10206 = some suffix10207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_9.l.l T4_7.r.r T5_8.r.l ([4607452910837859466] ++ tail) = some tail from by
      intro tail
      rfl) suffix10207
  | decide +kernel

theorem ok_root_9_7_8_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_9.l.l T4_7.r.r T5_8.r.r suffix10207 = some suffix10240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_9.l.l T4_7.r.r T5_8.r.r ([0, 511, 511, 511, 511, 4608313983514166126, 4608819110574678654, 4607901048010540106, 4608362276193502078, 511, 511, 511, 511, 4608441500892258886, 511, 1407, 511, 511, 511, 511, 511, 1407, 511, 1407, 1407, 511, 511, 511, 511, 511, 511, 1407, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix10240
  | decide +kernel

theorem ok_root_9_7_8_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_9.l.r T4_7.r.l T5_8.r.l suffix10240 = some suffix10240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_9.l.r T4_7.r.l T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10240
  | decide +kernel

theorem ok_root_9_7_8_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_9.l.r T4_7.r.l T5_8.r.r suffix10240 = some suffix10241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_9.l.r T4_7.r.l T5_8.r.r ([4384043277038773150] ++ tail) = some tail from by
      intro tail
      rfl) suffix10241
  | decide +kernel

theorem ok_root_9_7_8_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_9.l.r T4_7.r.r T5_8.r.l suffix10241 = some suffix10242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_9.l.r T4_7.r.r T5_8.r.l ([4607663682331014514] ++ tail) = some tail from by
      intro tail
      rfl) suffix10242
  | decide +kernel

theorem ok_root_9_7_8_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_9.l.r T4_7.r.r T5_8.r.r suffix10242 = some suffix10243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_9.l.r T4_7.r.r T5_8.r.r ([4608388376818631866] ++ tail) = some tail from by
      intro tail
      rfl) suffix10243
  | decide +kernel

theorem ok_root_9_7_8_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_9.l.l T4_7.r.l T5_8.r.l suffix10243 = some suffix10244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_9.l.l T4_7.r.l T5_8.r.l ([4608459273232457958] ++ tail) = some tail from by
      intro tail
      rfl) suffix10244
  | decide +kernel

theorem ok_root_9_7_8_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_9.l.l T4_7.r.l T5_8.r.r suffix10244 = some suffix10245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_9.l.l T4_7.r.l T5_8.r.r ([4411161983511224326] ++ tail) = some tail from by
      intro tail
      rfl) suffix10245
  | decide +kernel

theorem ok_root_9_7_8_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_9.l.l T4_7.r.r T5_8.r.l suffix10245 = some suffix10246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_9.l.l T4_7.r.r T5_8.r.l ([4607857393368179294] ++ tail) = some tail from by
      intro tail
      rfl) suffix10246
  | decide +kernel

theorem ok_root_9_7_8_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_9.l.l T4_7.r.r T5_8.r.r suffix10246 = some suffix10279 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_9.l.l T4_7.r.r T5_8.r.r ([0, 511, 511, 511, 511, 511, 511, 1407, 511, 511, 511, 511, 511, 4608749303658455086, 511, 4608397889241268454, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix10279
  | decide +kernel

theorem ok_root_9_7_8_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_9.l.r T4_7.r.l T5_8.r.l suffix10279 = some suffix10280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_9.l.r T4_7.r.l T5_8.r.l ([4608669971702849990] ++ tail) = some tail from by
      intro tail
      rfl) suffix10280
  | decide +kernel

theorem ok_root_9_7_8_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_9.l.r T4_7.r.l T5_8.r.r suffix10280 = some suffix10281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_9.l.r T4_7.r.l T5_8.r.r ([4492402209348124910] ++ tail) = some tail from by
      intro tail
      rfl) suffix10281
  | decide +kernel

theorem ok_root_9_7_8_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_9.l.r T4_7.r.r T5_8.r.l suffix10281 = some suffix10282 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_9.l.r T4_7.r.r T5_8.r.l ([4608032954761421606] ++ tail) = some tail from by
      intro tail
      rfl) suffix10282
  | decide +kernel

theorem ok_root_9_7_8_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_9.l.r T4_7.r.r T5_8.r.r suffix10282 = some suffix10283 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_9.l.r T4_7.r.r T5_8.r.r ([4608740151451730454] ++ tail) = some tail from by
      intro tail
      rfl) suffix10283
  | decide +kernel

theorem ok_root_9_7_8_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_9.l.l T4_7.r.l T5_8.r.l suffix10283 = some suffix10284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_9.l.l T4_7.r.l T5_8.r.l ([4535658830927091258] ++ tail) = some tail from by
      intro tail
      rfl) suffix10284
  | decide +kernel

theorem ok_root_9_7_8_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_9.l.l T4_7.r.l T5_8.r.r suffix10284 = some suffix10285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_9.l.l T4_7.r.l T5_8.r.r ([3762344896926299786] ++ tail) = some tail from by
      intro tail
      rfl) suffix10285
  | decide +kernel

theorem ok_root_9_7_8_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_9.l.l T4_7.r.r T5_8.r.l suffix10285 = some suffix10286 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_9.l.l T4_7.r.r T5_8.r.l ([4400023780396054410] ++ tail) = some tail from by
      intro tail
      rfl) suffix10286
  | decide +kernel

theorem ok_root_9_7_8_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_9.l.l T4_7.r.r T5_8.r.r suffix10286 = some suffix10319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_9.l.l T4_7.r.r T5_8.r.r ([0, 511, 511, 511, 511, 1407, 1407, 1407, 1407, 511, 511, 511, 511, 1407, 511, 1407, 511, 1407, 511, 1407, 511, 1407, 1407, 1407, 1407, 511, 511, 511, 511, 1407, 511, 1407, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix10319
  | decide +kernel

theorem ok_root_9_7_8_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_9.l.r T4_7.r.l T5_8.r.l suffix10319 = some suffix10320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_9.l.r T4_7.r.l T5_8.r.l ([4328959080220792658] ++ tail) = some tail from by
      intro tail
      rfl) suffix10320
  | decide +kernel

theorem ok_root_9_7_8_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_9.l.r T4_7.r.l T5_8.r.r suffix10320 = some suffix10321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_9.l.r T4_7.r.l T5_8.r.r ([3753566129801975658] ++ tail) = some tail from by
      intro tail
      rfl) suffix10321
  | decide +kernel

theorem ok_root_9_7_8_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_9.l.r T4_7.r.r T5_8.r.l suffix10321 = some suffix10322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_9.l.r T4_7.r.r T5_8.r.l ([4508303316492490834] ++ tail) = some tail from by
      intro tail
      rfl) suffix10322
  | decide +kernel

theorem ok_root_9_7_8_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_9.l.r T4_7.r.r T5_8.r.r suffix10322 = some suffix10323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_9.l.r T4_7.r.r T5_8.r.r ([4013939996611442850] ++ tail) = some tail from by
      intro tail
      rfl) suffix10323
  | decide +kernel

theorem ok_root_9_7_8_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_9.l.l T4_7.r.l T5_8.r.l suffix10323 = some suffix10356 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_9.l.l T4_7.r.l T5_8.r.l ([0, 4608015251115729822, 4608458900014285542, 4607707782803964962, 4608085576927011710, 4608146943620858898, 4608599354269459302, 4607821908892853386, 4608217252269032438, 223, 1179, 1179, 1179, 4608379893881340590, 1179, 4608041690775208766, 1179, 223, 1179, 4607408913410504138, 1179, 4607891994621605338, 4239269240979051986, 4607549393435465274, 4508944675512055298, 223, 223, 223, 223, 1179, 1179, 1179, 1179] ++ tail) = some tail from by
      intro tail
      rfl) suffix10356
  | decide +kernel

theorem ok_root_9_7_8_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_9.l.l T4_7.r.l T5_8.r.r suffix10356 = some suffix10389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_9.l.l T4_7.r.l T5_8.r.r ([0, 511, 511, 511, 511, 4266976195265323870, 3727133320297464806, 1407, 511, 511, 511, 511, 511, 1179, 3682246857370665686, 1179, 511, 1179, 511, 511, 511, 3816634048052123106, 3353440104509244962, 4041339444124177946, 511, 223, 511, 223, 511, 1179, 1179, 1179, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix10389
  | decide +kernel

theorem ok_root_9_7_8_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_9.l.l T4_7.r.r T5_8.r.l suffix10389 = some suffix10422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_9.l.l T4_7.r.r T5_8.r.l ([0, 4607409076242269362, 511, 1407, 1407, 4607514414828061970, 1407, 1407, 1407, 4607628883873440630, 1179, 4607338956216501274, 1407, 4607725417788867534, 4608068096208978742, 4607426702645617770, 1407, 4517117387636332130, 1407, 1407, 1407, 4607233129013950130, 1407, 4373002268229506882, 1407, 223, 223, 4445060025044780474, 1179, 4607461706947446090, 1179, 4571160591595554274, 1407] ++ tail) = some tail from by
      intro tail
      rfl) suffix10422
  | decide +kernel

theorem ok_root_9_7_8_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_9.l.l T4_7.r.r T5_8.r.r suffix10422 = some suffix10455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_9.l.l T4_7.r.r T5_8.r.r ([0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 1407, 511, 1407, 511, 511, 511, 511, 511, 1179, 511, 1179, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix10455
  | decide +kernel

theorem ok_root_9_7_8_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_9.l.r T4_7.r.l T5_8.r.l suffix10455 = some suffix10456 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_9.l.r T4_7.r.l T5_8.r.l ([4608450147096818762] ++ tail) = some tail from by
      intro tail
      rfl) suffix10456
  | decide +kernel

theorem ok_root_9_7_8_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_9.l.r T4_7.r.l T5_8.r.r suffix10456 = some suffix10457 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_9.l.r T4_7.r.l T5_8.r.r ([4006101505203717226] ++ tail) = some tail from by
      intro tail
      rfl) suffix10457
  | decide +kernel

theorem ok_root_9_7_8_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_9.l.r T4_7.r.r T5_8.r.l suffix10457 = some suffix10458 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_9.l.r T4_7.r.r T5_8.r.l ([4607707705770792354] ++ tail) = some tail from by
      intro tail
      rfl) suffix10458
  | decide +kernel

theorem ok_root_9_7_8_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_9.l.r T4_7.r.r T5_8.r.r suffix10458 = some suffix10490 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_9.l.r T4_7.r.r T5_8.r.r ([0, 1407, 1407, 1407, 1407, 3978807494843553122, 1407, 1407, 1407, 1407, 1407, 511, 4518747100847203238, 4186104769990230926, 1407, 1407, 1407, 1407, 1407, 1407, 3969185239091517338, 1407, 1407, 1407, 1179, 1179, 1407, 1407, 4158459311045744114, 1407, 1407, 1407] ++ tail) = some tail from by
      intro tail
      rfl) suffix10490
  | decide +kernel

theorem ok_root_9_7_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_11.r T3_9.l T4_7.r T5_8.r suffix10203 = some suffix10490 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_11.r T3_9.l T4_7.r T5_8.r suffix10204 = some suffix10490
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10283)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10243)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10240)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10206)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10205)
            · exact ok_root_9_7_8_b27_b0
            · exact ok_root_9_7_8_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10207)
            · exact ok_root_9_7_8_b27_b2
            · exact ok_root_9_7_8_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10241)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10240)
            · exact ok_root_9_7_8_b27_b4
            · exact ok_root_9_7_8_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10242)
            · exact ok_root_9_7_8_b27_b6
            · exact ok_root_9_7_8_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10279)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10245)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10244)
            · exact ok_root_9_7_8_b27_b8
            · exact ok_root_9_7_8_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10246)
            · exact ok_root_9_7_8_b27_b10
            · exact ok_root_9_7_8_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10281)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10280)
            · exact ok_root_9_7_8_b27_b12
            · exact ok_root_9_7_8_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10282)
            · exact ok_root_9_7_8_b27_b14
            · exact ok_root_9_7_8_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10323)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10319)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10285)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10284)
            · exact ok_root_9_7_8_b27_b16
            · exact ok_root_9_7_8_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10286)
            · exact ok_root_9_7_8_b27_b18
            · exact ok_root_9_7_8_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10321)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10320)
            · exact ok_root_9_7_8_b27_b20
            · exact ok_root_9_7_8_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10322)
            · exact ok_root_9_7_8_b27_b22
            · exact ok_root_9_7_8_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10455)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10389)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10356)
            · exact ok_root_9_7_8_b27_b24
            · exact ok_root_9_7_8_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10422)
            · exact ok_root_9_7_8_b27_b26
            · exact ok_root_9_7_8_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10457)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10456)
            · exact ok_root_9_7_8_b27_b28
            · exact ok_root_9_7_8_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10458)
            · exact ok_root_9_7_8_b27_b30
            · exact ok_root_9_7_8_b27_b31

theorem ok_root_9_7_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_11.r T3_9.r T4_7.l T5_8.l suffix10490 = some suffix10490 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_11.r T3_9.r T4_7.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10490
  | decide +kernel

theorem ok_root_9_7_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_11.r T3_9.r T4_7.l T5_8.r suffix10490 = some suffix10490 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_11.r T3_9.r T4_7.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10490
  | decide +kernel

theorem ok_root_9_7_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_11.r T3_9.r T4_7.r T5_8.l suffix10490 = some suffix10491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_11.r T3_9.r T4_7.r T5_8.l ([4607980607899924082] ++ tail) = some tail from by
      intro tail
      rfl) suffix10491
  | decide +kernel

theorem ok_root_9_7_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_11.r T3_9.r T4_7.r T5_8.r suffix10491 = some suffix10492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_11.r T3_9.r T4_7.r T5_8.r ([4609012358156105466] ++ tail) = some tail from by
      intro tail
      rfl) suffix10492
  | decide +kernel

theorem ok_root_9_7_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_11.v).add T3_9.v).add T4_7.v).add T5_8.v) T1_4 T2_11 T3_9 T4_7 T5_8 suffix10135 = some suffix10492 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_11 T3_9 T4_7 T5_8 suffix10136 = some suffix10492
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10161)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10143)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10143)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10137)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10136)
            · exact ok_root_9_7_8_b0
            · exact ok_root_9_7_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10138)
            · exact ok_root_9_7_8_b2
            · exact ok_root_9_7_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10143)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10143)
            · exact ok_root_9_7_8_b4
            · exact ok_root_9_7_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10143)
            · exact ok_root_9_7_8_b6
            · exact ok_root_9_7_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10160)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10145)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10144)
            · exact ok_root_9_7_8_b8
            · exact ok_root_9_7_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10146)
            · exact ok_root_9_7_8_b10
            · exact ok_root_9_7_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10160)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10160)
            · exact ok_root_9_7_8_b12
            · exact ok_root_9_7_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10160)
            · exact ok_root_9_7_8_b14
            · exact ok_root_9_7_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10174)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10174)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10163)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10162)
            · exact ok_root_9_7_8_b16
            · exact ok_root_9_7_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10164)
            · exact ok_root_9_7_8_b18
            · exact ok_root_9_7_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10174)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10174)
            · exact ok_root_9_7_8_b20
            · exact ok_root_9_7_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10174)
            · exact ok_root_9_7_8_b22
            · exact ok_root_9_7_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10490)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10189)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10179)
            · exact ok_root_9_7_8_b24
            · exact ok_root_9_7_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10203)
            · exact ok_root_9_7_8_b26
            · exact ok_root_9_7_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10490)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10490)
            · exact ok_root_9_7_8_b28
            · exact ok_root_9_7_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10491)
            · exact ok_root_9_7_8_b30
            · exact ok_root_9_7_8_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_11
