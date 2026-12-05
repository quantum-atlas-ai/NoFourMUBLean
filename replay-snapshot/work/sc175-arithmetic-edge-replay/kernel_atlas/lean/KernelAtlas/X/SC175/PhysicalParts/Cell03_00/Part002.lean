import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell03_00.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_5_6 : run_root_1_5 T5_6 suffix2749 = some suffix2750 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_6 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2750
  | decide +kernel

theorem ok_root_1_5_7 : run_root_1_5 T5_7 suffix2750 = some suffix2750 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2750
  | decide +kernel

theorem ok_root_1_5_8 : run_root_1_5 T5_8 suffix2750 = some suffix2750 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2750
  | decide +kernel

theorem ok_root_1_5_9 : run_root_1_5 T5_9 suffix2750 = some suffix2750 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2750
  | decide +kernel

theorem ok_root_1_5_10 : run_root_1_5 T5_10 suffix2750 = some suffix2750 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2750
  | decide +kernel

theorem ok_root_1_5_11 : run_root_1_5 T5_11 suffix2750 = some suffix2750 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2750
  | decide +kernel

theorem ok_root_1_5 : run_root_1 T4_5 suffix51 = some suffix2750 := by
  have h12 : allH [] run_root_1_5 suffix2750 = some suffix2750 := rfl
  have h11 := prepend (f := run_root_1_5) ok_root_1_5_11 h12
  have h10 := prepend (f := run_root_1_5) ok_root_1_5_10 h11
  have h9 := prepend (f := run_root_1_5) ok_root_1_5_9 h10
  have h8 := prepend (f := run_root_1_5) ok_root_1_5_8 h9
  have h7 := prepend (f := run_root_1_5) ok_root_1_5_7 h8
  have h6 := prepend (f := run_root_1_5) ok_root_1_5_6 h7
  have h5 := prepend (f := run_root_1_5) ok_root_1_5_5 h6
  have h4 := prepend (f := run_root_1_5) ok_root_1_5_4 h5
  have h3 := prepend (f := run_root_1_5) ok_root_1_5_3 h4
  have h2 := prepend (f := run_root_1_5) ok_root_1_5_2 h3
  have h1 := prepend (f := run_root_1_5) ok_root_1_5_1 h2
  have h0 := prepend (f := run_root_1_5) ok_root_1_5_0 h1
  exact h0

noncomputable def run_root_1_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_0.v).add T3_1.v).add T4_6.v).add v.v) T1_3 T2_0 T3_1 T4_6 v

theorem ok_root_1_6_0 : run_root_1_6 T5_0 suffix2750 = some suffix2750 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2750
  | decide +kernel

theorem ok_root_1_6_1 : run_root_1_6 T5_1 suffix2750 = some suffix2750 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2750
  | decide +kernel

theorem ok_root_1_6_2 : run_root_1_6 T5_2 suffix2750 = some suffix2750 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2750
  | decide +kernel

theorem ok_root_1_6_3 : run_root_1_6 T5_3 suffix2750 = some suffix2753 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_3 ([0, 3281314385632435178, 1939700385102962334] ++ tail) = some tail from by
      intro tail
      rfl) suffix2753
  | decide +kernel

theorem ok_root_1_6_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_4.l.v) T1_3.l T2_0.l T3_1.l T4_6.l T5_4.l suffix2754 = some suffix2886 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_4.l.v) T1_3.l T2_0.l T3_1.l T4_6.l T5_4.l ([0, 4249411160320776938, 5, 3916356258654854130, 0, 711, 711, 311, 711, 311, 711, 311, 711, 623, 711, 311, 1119, 311, 711, 311, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 5, 0, 311, 711, 311, 311, 711, 311, 311, 711, 311, 311, 711, 711, 711, 711, 4213857042525330558, 4159910981759146962, 3701076021148130998, 0, 1119, 623, 711, 711, 1119, 623, 1119, 311, 1119, 623, 1119, 623, 1119, 623, 1119, 1119, 711, 623, 711, 711, 1119, 623, 711, 711, 623, 711, 1119, 623, 1119, 711, 3737201961477348814, 0, 711, 311, 711, 1119, 311, 4034676348604653054, 311, 711, 711, 3427209307497054174, 311, 311, 711, 711, 711, 711, 711, 711, 711, 711, 711, 5, 0, 711, 711, 711, 711, 711, 711, 711, 5, 5, 0, 711, 711, 1119, 711, 711, 711, 711, 711, 711, 711, 711, 711, 1119, 711, 3646892621181230002] ++ tail) = some tail from by
      intro tail
      rfl) suffix2886
  | decide +kernel

theorem ok_root_1_6_4_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.l.l T4_6.l.l T5_4.r.l suffix2887 = some suffix2888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.l.l T4_6.l.l T5_4.r.l ([4546349428499290650] ++ tail) = some tail from by
      intro tail
      rfl) suffix2888
  | decide +kernel

theorem ok_root_1_6_4_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.l.l T4_6.l.l T5_4.r.r suffix2888 = some suffix2889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.l.l T4_6.l.l T5_4.r.r ([4609003947997608066] ++ tail) = some tail from by
      intro tail
      rfl) suffix2889
  | decide +kernel

theorem ok_root_1_6_4_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.l.l T4_6.l.r T5_4.r.l suffix2889 = some suffix2890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.l.l T4_6.l.r T5_4.r.l ([4510452963516356890] ++ tail) = some tail from by
      intro tail
      rfl) suffix2890
  | decide +kernel

theorem ok_root_1_6_4_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.l.l T4_6.l.r T5_4.r.r suffix2890 = some suffix2891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.l.l T4_6.l.r T5_4.r.r ([4609153906604578594] ++ tail) = some tail from by
      intro tail
      rfl) suffix2891
  | decide +kernel

theorem ok_root_1_6_4_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.l.r T4_6.l.l T5_4.r.l suffix2891 = some suffix2924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.l.r T4_6.l.l T5_4.r.l ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 711, 623, 711, 711, 711, 623, 311, 311, 623, 623, 623, 623, 623, 623, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix2924
  | decide +kernel

theorem ok_root_1_6_4_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.l.r T4_6.l.l T5_4.r.r suffix2924 = some suffix2957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.l.r T4_6.l.l T5_4.r.r ([0, 623, 623, 311, 711, 311, 623, 311, 311, 311, 623, 311, 311, 311, 311, 311, 311, 623, 623, 711, 711, 623, 623, 311, 711, 623, 623, 623, 623, 623, 623, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix2957
  | decide +kernel

theorem ok_root_1_6_4_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.l.r T4_6.l.r T5_4.r.l suffix2957 = some suffix2989 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.l.r T4_6.l.r T5_4.r.l ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 711, 711, 711, 311, 311, 311, 311, 711, 311, 711, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix2989
  | decide +kernel

theorem ok_root_1_6_4_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.l.r T4_6.l.r T5_4.r.r suffix2989 = some suffix3022 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.l.r T4_6.l.r T5_4.r.r ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 711, 711, 711, 711, 311, 311, 311, 311, 311, 623, 311, 711, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix3022
  | decide +kernel

theorem ok_root_1_6_4_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.l.l T4_6.l.l T5_4.r.l suffix3022 = some suffix3023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.l.l T4_6.l.l T5_4.r.l ([4510821621707054042] ++ tail) = some tail from by
      intro tail
      rfl) suffix3023
  | decide +kernel

theorem ok_root_1_6_4_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.l.l T4_6.l.l T5_4.r.r suffix3023 = some suffix3024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.l.l T4_6.l.l T5_4.r.r ([4609478464159128138] ++ tail) = some tail from by
      intro tail
      rfl) suffix3024
  | decide +kernel

theorem ok_root_1_6_4_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.l.l T4_6.l.r T5_4.r.l suffix3024 = some suffix3025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.l.l T4_6.l.r T5_4.r.l ([4456919618665061074] ++ tail) = some tail from by
      intro tail
      rfl) suffix3025
  | decide +kernel

theorem ok_root_1_6_4_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.l.l T4_6.l.r T5_4.r.r suffix3025 = some suffix3026 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.l.l T4_6.l.r T5_4.r.r ([4609646070719592690] ++ tail) = some tail from by
      intro tail
      rfl) suffix3026
  | decide +kernel

theorem ok_root_1_6_4_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.l.r T4_6.l.l T5_4.r.l suffix3026 = some suffix3059 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.l.r T4_6.l.l T5_4.r.l ([0, 623, 311, 311, 311, 311, 311, 311, 311, 623, 623, 623, 311, 623, 311, 311, 311, 623, 623, 623, 623, 623, 623, 311, 311, 623, 623, 623, 623, 623, 623, 623, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix3059
  | decide +kernel

theorem ok_root_1_6_4_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.l.r T4_6.l.l T5_4.r.r suffix3059 = some suffix3092 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.l.r T4_6.l.l T5_4.r.r ([0, 623, 623, 311, 311, 311, 311, 311, 311, 623, 623, 311, 623, 311, 623, 311, 311, 623, 623, 623, 623, 623, 623, 311, 311, 623, 623, 623, 623, 623, 623, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix3092
  | decide +kernel

theorem ok_root_1_6_4_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.l.r T4_6.l.r T5_4.r.l suffix3092 = some suffix3125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.l.r T4_6.l.r T5_4.r.l ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 711, 311, 711, 311, 311, 311, 311, 311, 623, 623, 711, 711, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix3125
  | decide +kernel

theorem ok_root_1_6_4_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.l.r T4_6.l.r T5_4.r.r suffix3125 = some suffix3158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.l.r T4_6.l.r T5_4.r.r ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 623, 311, 311, 311, 311, 311, 311, 623, 623, 311, 623, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix3158
  | decide +kernel

theorem ok_root_1_6_4_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.l.l T4_6.l.l T5_4.r.l suffix3158 = some suffix3159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.l.l T4_6.l.l T5_4.r.l ([4303331236744534386] ++ tail) = some tail from by
      intro tail
      rfl) suffix3159
  | decide +kernel

theorem ok_root_1_6_4_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.l.l T4_6.l.l T5_4.r.r suffix3159 = some suffix3160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.l.l T4_6.l.l T5_4.r.r ([4609241571425081330] ++ tail) = some tail from by
      intro tail
      rfl) suffix3160
  | decide +kernel

theorem ok_root_1_6_4_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.l.l T4_6.l.r T5_4.r.l suffix3160 = some suffix3161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.l.l T4_6.l.r T5_4.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3161
  | decide +kernel

theorem ok_root_1_6_4_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.l.l T4_6.l.r T5_4.r.r suffix3161 = some suffix3162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.l.l T4_6.l.r T5_4.r.r ([4609382733947418250] ++ tail) = some tail from by
      intro tail
      rfl) suffix3162
  | decide +kernel

theorem ok_root_1_6_4_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.l.r T4_6.l.l T5_4.r.l suffix3162 = some suffix3192 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.l.r T4_6.l.l T5_4.r.l ([0, 711, 711, 711, 711, 711, 711, 711, 711, 623, 623, 711, 623, 711, 623, 711, 623, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711] ++ tail) = some tail from by
      intro tail
      rfl) suffix3192
  | decide +kernel

theorem ok_root_1_6_4_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.l.r T4_6.l.l T5_4.r.r suffix3192 = some suffix3225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.l.r T4_6.l.l T5_4.r.r ([0, 711, 711, 711, 711, 711, 711, 711, 711, 623, 623, 623, 623, 623, 623, 623, 623, 711, 711, 711, 711, 711, 711, 711, 711, 623, 623, 711, 711, 623, 623, 711, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix3225
  | decide +kernel

theorem ok_root_1_6_4_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.l.r T4_6.l.r T5_4.r.l suffix3225 = some suffix3242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.l.r T4_6.l.r T5_4.r.l ([0, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711] ++ tail) = some tail from by
      intro tail
      rfl) suffix3242
  | decide +kernel

theorem ok_root_1_6_4_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.l.r T4_6.l.r T5_4.r.r suffix3242 = some suffix3268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.l.r T4_6.l.r T5_4.r.r ([0, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 623, 311, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711] ++ tail) = some tail from by
      intro tail
      rfl) suffix3268
  | decide +kernel

theorem ok_root_1_6_4_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.l.l T4_6.l.l T5_4.r.l suffix3268 = some suffix3269 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.l.l T4_6.l.l T5_4.r.l ([4258708329980762874] ++ tail) = some tail from by
      intro tail
      rfl) suffix3269
  | decide +kernel

theorem ok_root_1_6_4_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.l.l T4_6.l.l T5_4.r.r suffix3269 = some suffix3270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.l.l T4_6.l.l T5_4.r.r ([4609680903248058810] ++ tail) = some tail from by
      intro tail
      rfl) suffix3270
  | decide +kernel

theorem ok_root_1_6_4_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.l.l T4_6.l.r T5_4.r.l suffix3270 = some suffix3271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.l.l T4_6.l.r T5_4.r.l ([4213787090728524290] ++ tail) = some tail from by
      intro tail
      rfl) suffix3271
  | decide +kernel

theorem ok_root_1_6_4_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.l.l T4_6.l.r T5_4.r.r suffix3271 = some suffix3272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.l.l T4_6.l.r T5_4.r.r ([4609839722330593362] ++ tail) = some tail from by
      intro tail
      rfl) suffix3272
  | decide +kernel

theorem ok_root_1_6_4_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.l.r T4_6.l.l T5_4.r.l suffix3272 = some suffix3305 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.l.r T4_6.l.l T5_4.r.l ([0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 711, 623, 711, 623, 711, 623, 711, 623, 623, 623, 711, 623, 623, 623, 711, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix3305
  | decide +kernel

theorem ok_root_1_6_4_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.l.r T4_6.l.l T5_4.r.r suffix3305 = some suffix3338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.l.r T4_6.l.l T5_4.r.r ([0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 391, 623, 623, 623, 391, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 391, 623, 391, 623, 391, 623, 391] ++ tail) = some tail from by
      intro tail
      rfl) suffix3338
  | decide +kernel

theorem ok_root_1_6_4_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.l.r T4_6.l.r T5_4.r.l suffix3338 = some suffix3368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.l.r T4_6.l.r T5_4.r.l ([0, 711, 623, 711, 711, 711, 623, 711, 311, 711, 623, 711, 711, 711, 623, 711, 711, 711, 711, 711, 711, 711, 711, 711, 623, 711, 711, 623, 711, 711] ++ tail) = some tail from by
      intro tail
      rfl) suffix3368
  | decide +kernel

theorem ok_root_1_6_4_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.l.r T4_6.l.r T5_4.r.r suffix3368 = some suffix3401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.l.r T4_6.l.r T5_4.r.r ([0, 623, 623, 711, 711, 311, 623, 311, 311, 623, 623, 623, 623, 623, 623, 311, 311, 623, 623, 711, 711, 623, 623, 711, 711, 623, 623, 711, 623, 623, 623, 623, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix3401
  | decide +kernel

theorem ok_root_1_6_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_4.r.v) T1_3.l T2_0.l T3_1.l T4_6.l T5_4.r suffix2886 = some suffix3401 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_0.l T3_1.l T4_6.l T5_4.r suffix2887 = some suffix3401
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3158)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3022)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2891)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2889)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2888)
            · exact ok_root_1_6_4_b1_b0
            · exact ok_root_1_6_4_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2890)
            · exact ok_root_1_6_4_b1_b2
            · exact ok_root_1_6_4_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2957)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2924)
            · exact ok_root_1_6_4_b1_b4
            · exact ok_root_1_6_4_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2989)
            · exact ok_root_1_6_4_b1_b6
            · exact ok_root_1_6_4_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3026)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3024)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3023)
            · exact ok_root_1_6_4_b1_b8
            · exact ok_root_1_6_4_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3025)
            · exact ok_root_1_6_4_b1_b10
            · exact ok_root_1_6_4_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3092)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3059)
            · exact ok_root_1_6_4_b1_b12
            · exact ok_root_1_6_4_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3125)
            · exact ok_root_1_6_4_b1_b14
            · exact ok_root_1_6_4_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3268)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3162)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3160)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3159)
            · exact ok_root_1_6_4_b1_b16
            · exact ok_root_1_6_4_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3161)
            · exact ok_root_1_6_4_b1_b18
            · exact ok_root_1_6_4_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3225)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3192)
            · exact ok_root_1_6_4_b1_b20
            · exact ok_root_1_6_4_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3242)
            · exact ok_root_1_6_4_b1_b22
            · exact ok_root_1_6_4_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3272)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3270)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3269)
            · exact ok_root_1_6_4_b1_b24
            · exact ok_root_1_6_4_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3271)
            · exact ok_root_1_6_4_b1_b26
            · exact ok_root_1_6_4_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3338)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3305)
            · exact ok_root_1_6_4_b1_b28
            · exact ok_root_1_6_4_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3368)
            · exact ok_root_1_6_4_b1_b30
            · exact ok_root_1_6_4_b1_b31

theorem ok_root_1_6_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_4.l.v) T1_3.l T2_0.l T3_1.l T4_6.r T5_4.l suffix3401 = some suffix3404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_4.l.v) T1_3.l T2_0.l T3_1.l T4_6.r T5_4.l ([0, 4204569600865605994, 4025362243779566586] ++ tail) = some tail from by
      intro tail
      rfl) suffix3404
  | decide +kernel

theorem ok_root_1_6_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_4.r.v) T1_3.l T2_0.l T3_1.l T4_6.r T5_4.r suffix3404 = some suffix3523 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_4.r.v) T1_3.l T2_0.l T3_1.l T4_6.r T5_4.r ([0, 4492570849798264874, 4609321418738709962, 0, 311, 311, 311, 311, 311, 711, 311, 311, 4608805175564800342, 4430047953662515674, 4609840035485988754, 4610033935819495010, 0, 311, 311, 711, 311, 311, 311, 711, 311, 4520493311684778794, 311, 311, 311, 311, 711, 711, 311, 311, 311, 711, 711, 711, 311, 311, 311, 0, 311, 311, 311, 4609215530728510954, 311, 311, 311, 311, 311, 311, 4610165134059551098, 767, 311, 311, 311, 311, 311, 711, 711, 711, 311, 311, 311, 311, 711, 711, 711, 711, 311, 311, 311, 311, 4565741800614008930, 4610078645968016374, 4285467501032117810, 4609181506207044118, 5, 4601000108178282218, 0, 711, 711, 711, 711, 711, 711, 711, 711, 711, 0, 711, 711, 711, 311, 311, 711, 711, 711, 711, 711, 711, 311, 311, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 4610377919599186566] ++ tail) = some tail from by
      intro tail
      rfl) suffix3523
  | decide +kernel

theorem ok_root_1_6_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_4.l.v) T1_3.l T2_0.l T3_1.r T4_6.l T5_4.l suffix3523 = some suffix3756 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_4.l.v) T1_3.l T2_0.l T3_1.r T4_6.l T5_4.l ([0, 2921334303625322262, 0, 1119, 311, 1119, 311, 1119, 1119, 1119, 311, 1119, 311, 1119, 311, 1119, 311, 1119, 311, 1119, 711, 1119, 711, 1119, 1119, 1119, 1119, 1119, 711, 1119, 711, 1119, 1119, 1119, 1119, 3227825780805344550, 0, 1119, 311, 311, 311, 311, 311, 311, 1119, 311, 311, 711, 1119, 1119, 311, 311, 1119, 311, 311, 1285065207051812622, 0, 1119, 1119, 1119, 1119, 1119, 1119, 311, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 0, 311, 311, 311, 1119, 1742160909902966398, 0, 1119, 311, 1119, 311, 1119, 1119, 1119, 311, 1119, 1119, 1119, 311, 1119, 1119, 1119, 311, 1119, 1119, 1119, 711, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 2021322737487113422, 0, 1119, 311, 2499081722534219214, 311, 1119, 311, 311, 1119, 311, 311, 1119, 311, 311, 1119, 311, 311, 1119, 311, 311, 1119, 711, 711, 1119, 1119, 311, 7770339084831602, 0, 1119, 1119, 1119, 311, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1528624624107130198, 5, 0, 1119, 711, 711, 1119, 1119, 1119, 711, 1119, 711, 1119, 1119, 1119, 1119, 1119, 1119, 711, 711, 1119, 1119, 0, 711, 711, 711, 711, 711, 0, 1119, 1119, 1119, 1119, 1119, 1119, 0, 1119, 1035597540844875374, 0, 1119, 711, 1119, 711, 1119, 1119, 1119, 1119, 1119, 711, 1119, 1119, 1119, 711, 1119, 1119, 1119, 711, 1119, 1119, 0, 711, 711, 711, 711, 711, 711, 1119, 1119, 711, 711, 711, 1119, 317595932152164350, 1119425979275275206] ++ tail) = some tail from by
      intro tail
      rfl) suffix3756
  | decide +kernel

theorem ok_root_1_6_4_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_6.l.l T5_4.r.l suffix3757 = some suffix3790 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_6.l.l T5_4.r.l ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 711, 711, 311, 311, 1119, 1119, 311, 311, 711, 311, 311, 311, 1119, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix3790
  | decide +kernel

theorem ok_root_1_6_4_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_6.l.l T5_4.r.r suffix3790 = some suffix3823 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_6.l.l T5_4.r.r ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 711, 3395905610152100646, 311, 311, 1119, 2278829026064491182, 311, 311, 311, 623, 311, 311, 311, 623, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix3823
  | decide +kernel

theorem ok_root_1_6_4_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_6.l.r T5_4.r.l suffix3823 = some suffix3856 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_6.l.r T5_4.r.l ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix3856
  | decide +kernel

theorem ok_root_1_6_4_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_6.l.r T5_4.r.r suffix3856 = some suffix3889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_6.l.r T5_4.r.r ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix3889
  | decide +kernel

theorem ok_root_1_6_4_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_6.l.l T5_4.r.l suffix3889 = some suffix3917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_6.l.l T5_4.r.l ([0, 1119, 311, 311, 311, 311, 311, 311, 311, 1119, 1119, 311, 311, 1119, 1119, 1119, 311, 1119, 1119, 1119, 1119, 1119, 311, 311, 1119, 1119, 1119, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix3917
  | decide +kernel

theorem ok_root_1_6_4_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_6.l.l T5_4.r.r suffix3917 = some suffix3918 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_6.l.l T5_4.r.r ([680052063626392922] ++ tail) = some tail from by
      intro tail
      rfl) suffix3918
  | decide +kernel

theorem ok_root_1_6_4_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_6.l.r T5_4.r.l suffix3918 = some suffix3937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_6.l.r T5_4.r.l ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix3937
  | decide +kernel

theorem ok_root_1_6_4_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_6.l.r T5_4.r.r suffix3937 = some suffix3958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_6.l.r T5_4.r.r ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix3958
  | decide +kernel

theorem ok_root_1_6_4_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_6.l.l T5_4.r.l suffix3958 = some suffix3991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_6.l.l T5_4.r.l ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 623, 311, 311, 311, 1119, 311, 311, 311, 623, 623, 311, 311, 623, 623, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix3991
  | decide +kernel

theorem ok_root_1_6_4_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_6.l.l T5_4.r.r suffix3991 = some suffix4024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_6.l.l T5_4.r.r ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 623, 311, 311, 311, 311, 311, 311, 623, 623, 311, 311, 311, 623, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix4024
  | decide +kernel

theorem ok_root_1_6_4_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_6.l.r T5_4.r.l suffix4024 = some suffix4057 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_6.l.r T5_4.r.l ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix4057
  | decide +kernel

theorem ok_root_1_6_4_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_6.l.r T5_4.r.r suffix4057 = some suffix4090 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_6.l.r T5_4.r.r ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix4090
  | decide +kernel

theorem ok_root_1_6_4_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_6.l.l T5_4.r.l suffix4090 = some suffix4123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_6.l.l T5_4.r.l ([0, 311, 311, 311, 311, 1119, 1119, 311, 311, 1119, 311, 311, 311, 1119, 1119, 311, 311, 1119, 1119, 311, 311, 1119, 1119, 1119, 311, 1119, 623, 311, 311, 1119, 1119, 1119, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix4123
  | decide +kernel

theorem ok_root_1_6_4_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_6.l.l T5_4.r.r suffix4123 = some suffix4156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_6.l.l T5_4.r.r ([0, 311, 311, 311, 311, 311, 17, 311, 311, 311, 311, 311, 311, 1119, 6011731981252282, 311, 311, 311, 623, 311, 311, 1119, 1119, 311, 311, 623, 623, 311, 311, 1119, 1119, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix4156
  | decide +kernel

theorem ok_root_1_6_4_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_6.l.r T5_4.r.l suffix4156 = some suffix4189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_6.l.r T5_4.r.l ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix4189
  | decide +kernel

theorem ok_root_1_6_4_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_6.l.r T5_4.r.r suffix4189 = some suffix4222 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_6.l.r T5_4.r.r ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix4222
  | decide +kernel

theorem ok_root_1_6_4_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_6.l.l T5_4.r.l suffix4222 = some suffix4255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_6.l.l T5_4.r.l ([0, 711, 711, 711, 711, 1119, 1119, 711, 711, 711, 623, 711, 711, 1119, 711, 711, 711, 711, 711, 711, 711, 1119, 1119, 711, 711, 711, 711, 711, 711, 1119, 711, 711, 711] ++ tail) = some tail from by
      intro tail
      rfl) suffix4255
  | decide +kernel

theorem ok_root_1_6_4_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_6.l.l T5_4.r.r suffix4255 = some suffix4288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_6.l.l T5_4.r.r ([0, 711, 711, 711, 711, 1119, 1119, 711, 711, 623, 623, 623, 623, 711, 623, 311, 711, 711, 711, 711, 711, 1119, 2035634942707138894, 711, 711, 711, 623, 711, 711, 711, 1119, 711, 711] ++ tail) = some tail from by
      intro tail
      rfl) suffix4288
  | decide +kernel

theorem ok_root_1_6_4_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_6.l.r T5_4.r.l suffix4288 = some suffix4314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_6.l.r T5_4.r.l ([0, 711, 711, 711, 711, 711, 311, 711, 311, 711, 311, 711, 311, 311, 311, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711] ++ tail) = some tail from by
      intro tail
      rfl) suffix4314
  | decide +kernel

theorem ok_root_1_6_4_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_6.l.r T5_4.r.r suffix4314 = some suffix4343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_6.l.r T5_4.r.r ([0, 711, 711, 311, 711, 311, 711, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711] ++ tail) = some tail from by
      intro tail
      rfl) suffix4343
  | decide +kernel

theorem ok_root_1_6_4_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_6.l.l T5_4.r.l suffix4343 = some suffix4370 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_6.l.l T5_4.r.l ([0, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119] ++ tail) = some tail from by
      intro tail
      rfl) suffix4370
  | decide +kernel

theorem ok_root_1_6_4_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_6.l.l T5_4.r.r suffix4370 = some suffix4396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_6.l.l T5_4.r.r ([0, 1119, 1121404750373900806, 1119, 1085376090802377006, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 824167415519367494, 1119, 833209910815420534, 1119, 1119, 711, 1119, 1119, 1119, 1119, 1119] ++ tail) = some tail from by
      intro tail
      rfl) suffix4396
  | decide +kernel

theorem ok_root_1_6_4_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_6.l.r T5_4.r.l suffix4396 = some suffix4404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_6.l.r T5_4.r.l ([0, 1119, 1119, 311, 311, 1119, 1119, 711] ++ tail) = some tail from by
      intro tail
      rfl) suffix4404
  | decide +kernel

theorem ok_root_1_6_4_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_6.l.r T5_4.r.r suffix4404 = some suffix4421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_6.l.r T5_4.r.r ([0, 1119, 1058354630502379590, 311, 311, 311, 311, 311, 311, 311, 711, 711, 711, 711, 711, 1119, 1119] ++ tail) = some tail from by
      intro tail
      rfl) suffix4421
  | decide +kernel

theorem ok_root_1_6_4_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.r.l T4_6.l.l T5_4.r.l suffix4421 = some suffix4454 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.r.l T4_6.l.l T5_4.r.l ([0, 623, 623, 711, 623, 1119, 623, 711, 311, 623, 623, 623, 623, 1119, 623, 711, 623, 711, 623, 711, 623, 1119, 711, 711, 711, 711, 623, 711, 623, 1119, 623, 711, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix4454
  | decide +kernel

theorem ok_root_1_6_4_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.r.l T4_6.l.l T5_4.r.r suffix4454 = some suffix4487 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.r.l T4_6.l.l T5_4.r.r ([0, 623, 623, 311, 623, 623, 623, 311, 311, 623, 623, 623, 623, 623, 623, 311, 311, 623, 623, 623, 623, 623, 623, 623, 623, 623, 391, 623, 623, 623, 623, 623, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix4487
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_00
