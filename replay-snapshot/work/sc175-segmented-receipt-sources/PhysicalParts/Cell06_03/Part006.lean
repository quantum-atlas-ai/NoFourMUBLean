import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_03.Part005

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_3_8 : run_root_2_3 T5_8 suffix6864 = some suffix6865 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_8 ([3170779134941700102] ++ tail) = some tail from by
      intro tail
      rfl) suffix6865
  | decide +kernel

theorem ok_root_2_3_9 : run_root_2_3 T5_9 suffix6865 = some suffix6865 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6865
  | decide +kernel

theorem ok_root_2_3_10 : run_root_2_3 T5_10 suffix6865 = some suffix6865 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6865
  | decide +kernel

theorem ok_root_2_3_11 : run_root_2_3 T5_11 suffix6865 = some suffix6865 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6865
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix298 = some suffix6865 := by
  have h12 : allH [] run_root_2_3 suffix6865 = some suffix6865 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_3.v).add T3_2.v).add T4_4.v).add v.v) T1_6 T2_3 T3_2 T4_4 v

theorem ok_root_2_4_0 : run_root_2_4 T5_0 suffix6865 = some suffix6865 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6865
  | decide +kernel

theorem ok_root_2_4_1 : run_root_2_4 T5_1 suffix6865 = some suffix6865 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6865
  | decide +kernel

theorem ok_root_2_4_2 : run_root_2_4 T5_2 suffix6865 = some suffix6865 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6865
  | decide +kernel

theorem ok_root_2_4_3 : run_root_2_4 T5_3 suffix6865 = some suffix6865 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6865
  | decide +kernel

theorem ok_root_2_4_4 : run_root_2_4 T5_4 suffix6865 = some suffix6865 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6865
  | decide +kernel

theorem ok_root_2_4_5 : run_root_2_4 T5_5 suffix6865 = some suffix6866 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_5 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix6866
  | decide +kernel

theorem ok_root_2_4_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_3.l T3_2.l T4_4.l T5_6.l suffix6867 = some suffix6868 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_3.l T3_2.l T4_4.l T5_6.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix6868
  | decide +kernel

theorem ok_root_2_4_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_3.l T3_2.l T4_4.l T5_6.r suffix6868 = some suffix6875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_3.l T3_2.l T4_4.l T5_6.r ([0, 21, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix6875
  | decide +kernel

theorem ok_root_2_4_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_3.l T3_2.l T4_4.r T5_6.l suffix6875 = some suffix6875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_3.l T3_2.l T4_4.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6875
  | decide +kernel

theorem ok_root_2_4_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_3.l T3_2.l T4_4.r T5_6.r suffix6875 = some suffix6875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_3.l T3_2.l T4_4.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6875
  | decide +kernel

theorem ok_root_2_4_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_3.l T3_2.r T4_4.l T5_6.l suffix6875 = some suffix6876 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_3.l T3_2.r T4_4.l T5_6.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix6876
  | decide +kernel

theorem ok_root_2_4_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_3.l T3_2.r T4_4.l T5_6.r suffix6876 = some suffix6919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_3.l T3_2.r T4_4.l T5_6.r ([0, 21, 21, 21, 21, 21, 21, 0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 21, 21, 0, 263, 263, 263, 21, 21, 263, 1107, 263, 263, 263, 263, 263, 263, 263, 263, 263, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix6919
  | decide +kernel

theorem ok_root_2_4_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_3.l T3_2.r T4_4.r T5_6.l suffix6919 = some suffix6919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_3.l T3_2.r T4_4.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6919
  | decide +kernel

theorem ok_root_2_4_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_3.l T3_2.r T4_4.r T5_6.r suffix6919 = some suffix6920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_3.l T3_2.r T4_4.r T5_6.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix6920
  | decide +kernel

theorem ok_root_2_4_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_3.r T3_2.l T4_4.l T5_6.l suffix6920 = some suffix6920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_3.r T3_2.l T4_4.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6920
  | decide +kernel

theorem ok_root_2_4_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_3.r T3_2.l T4_4.l T5_6.r suffix6920 = some suffix6924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_3.r T3_2.l T4_4.l T5_6.r ([0, 21, 8151018617593510, 845670513417133550] ++ tail) = some tail from by
      intro tail
      rfl) suffix6924
  | decide +kernel

theorem ok_root_2_4_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_3.r T3_2.l T4_4.r T5_6.l suffix6924 = some suffix6924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_3.r T3_2.l T4_4.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6924
  | decide +kernel

theorem ok_root_2_4_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_3.r T3_2.l T4_4.r T5_6.r suffix6924 = some suffix6924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_3.r T3_2.l T4_4.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6924
  | decide +kernel

theorem ok_root_2_4_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_3.r T3_2.r T4_4.l T5_6.l suffix6924 = some suffix6925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_3.r T3_2.r T4_4.l T5_6.l ([7497039748427086] ++ tail) = some tail from by
      intro tail
      rfl) suffix6925
  | decide +kernel

theorem ok_root_2_4_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_3.r T3_2.r T4_4.l T5_6.r suffix6925 = some suffix6969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_3.r T3_2.r T4_4.l T5_6.r ([0, 592700662630850414, 628378053659148286, 1159740962302336806, 7628723512508086, 7610882892955606, 21, 7400376945753934, 0, 263, 263, 21, 21, 263, 21, 565617783665319934, 263, 21, 637482121128394750, 979483005577920510, 556628116433608702, 263, 263, 21, 263, 263, 263, 21, 263, 263, 263, 859, 263, 859, 263, 859, 859, 21, 21, 70775532215844862, 791087229475757822, 241543337021407230, 772607307610595318, 7839031409319934] ++ tail) = some tail from by
      intro tail
      rfl) suffix6969
  | decide +kernel

theorem ok_root_2_4_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_3.r T3_2.r T4_4.r T5_6.l suffix6969 = some suffix6969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_3.r T3_2.r T4_4.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6969
  | decide +kernel

theorem ok_root_2_4_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_3.r T3_2.r T4_4.r T5_6.r suffix6969 = some suffix6970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_3.r T3_2.r T4_4.r T5_6.r ([7706875040648262] ++ tail) = some tail from by
      intro tail
      rfl) suffix6970
  | decide +kernel

theorem ok_root_2_4_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_3.l T3_2.l T4_4.l T5_6.l suffix6970 = some suffix6971 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_3.l T3_2.l T4_4.l T5_6.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix6971
  | decide +kernel

theorem ok_root_2_4_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_6.r.v) T1_6.r T2_3.l T3_2.l T4_4.l T5_6.r suffix6971 = some suffix6994 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_6.r.v) T1_6.r T2_3.l T3_2.l T4_4.l T5_6.r ([0, 21, 21, 21, 0, 263, 263, 21, 263, 263, 263, 263, 21, 263, 21, 21, 263, 263, 21, 21, 21, 21, 8855039228372706] ++ tail) = some tail from by
      intro tail
      rfl) suffix6994
  | decide +kernel

theorem ok_root_2_4_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_3.l T3_2.l T4_4.r T5_6.l suffix6994 = some suffix6994 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_3.l T3_2.l T4_4.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6994
  | decide +kernel

theorem ok_root_2_4_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_3.l T3_2.l T4_4.r T5_6.r suffix6994 = some suffix6994 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_3.l T3_2.l T4_4.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6994
  | decide +kernel

theorem ok_root_2_4_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_3.l T3_2.r T4_4.l T5_6.l suffix6994 = some suffix6995 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_3.l T3_2.r T4_4.l T5_6.l ([7532489578998674] ++ tail) = some tail from by
      intro tail
      rfl) suffix6995
  | decide +kernel

theorem ok_root_2_4_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_4.l.v).add T5_6.r.v) T1_6.r T2_3.l T3_2.r T4_4.l T5_6.r suffix6995 = some suffix7118 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_4.l.v).add T5_6.r.v) T1_6.r T2_3.l T3_2.r T4_4.l T5_6.r ([0, 21, 21, 21, 21, 0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 21, 21, 0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 21, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 859, 263, 21, 21, 21, 21, 21, 21, 0, 263, 263, 21, 263, 263, 263, 263, 263, 263, 263, 263, 21, 263, 21, 21, 21, 263, 21, 21, 263, 21, 21, 21, 263, 21, 21, 21, 7708505127914590, 0, 263, 263, 263, 21, 263, 21, 263, 263, 859, 263, 263, 263, 859, 263, 21, 263, 21, 21, 1164755586918865146, 21, 8012046833572738, 263, 21, 263, 277872001667746746, 263, 21, 859, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix7118
  | decide +kernel

theorem ok_root_2_4_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_3.l T3_2.r T4_4.r T5_6.l suffix7118 = some suffix7118 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_3.l T3_2.r T4_4.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7118
  | decide +kernel

theorem ok_root_2_4_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_3.l T3_2.r T4_4.r T5_6.r suffix7118 = some suffix7119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_3.l T3_2.r T4_4.r T5_6.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix7119
  | decide +kernel

theorem ok_root_2_4_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_3.r T3_2.l T4_4.l T5_6.l suffix7119 = some suffix7120 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_3.r T3_2.l T4_4.l T5_6.l ([7813381194664866] ++ tail) = some tail from by
      intro tail
      rfl) suffix7120
  | decide +kernel

theorem ok_root_2_4_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_6.r.v) T1_6.r T2_3.r T3_2.l T4_4.l T5_6.r suffix7120 = some suffix7133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_6.r.v) T1_6.r T2_3.r T3_2.l T4_4.l T5_6.r ([0, 630499592573028442, 8063623319948470, 8695925087357786, 21, 8432295389076910, 810379660659325706, 1508595931722466246, 8362552666950394, 666528998274721314, 21, 8977133210479378, 1661445640185693658] ++ tail) = some tail from by
      intro tail
      rfl) suffix7133
  | decide +kernel

theorem ok_root_2_4_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_3.r T3_2.l T4_4.r T5_6.l suffix7133 = some suffix7133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_3.r T3_2.l T4_4.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7133
  | decide +kernel

theorem ok_root_2_4_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_3.r T3_2.l T4_4.r T5_6.r suffix7133 = some suffix7133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_3.r T3_2.l T4_4.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7133
  | decide +kernel

theorem ok_root_2_4_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_3.r T3_2.r T4_4.l T5_6.l suffix7133 = some suffix7142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_3.r T3_2.r T4_4.l T5_6.l ([0, 21, 7567493620682174, 7822022626438694, 7611259714481814, 7813552230321302, 7681859641150734, 7975859446803734, 7760741396057510] ++ tail) = some tail from by
      intro tail
      rfl) suffix7142
  | decide +kernel

theorem ok_root_2_4_6_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_4.l.l T5_6.r.l suffix7143 = some suffix7144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_4.l.l T5_6.r.l ([7787009851960694] ++ tail) = some tail from by
      intro tail
      rfl) suffix7144
  | decide +kernel

theorem ok_root_2_4_6_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_4.l.l T5_6.r.r suffix7144 = some suffix7177 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_4.l.l T5_6.r.r ([0, 263, 263, 21, 263, 263, 263, 263, 263, 263, 263, 21, 263, 263, 263, 859, 263, 263, 263, 21, 263, 263, 263, 263, 263, 263, 263, 859, 263, 263, 263, 859, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix7177
  | decide +kernel

theorem ok_root_2_4_6_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_4.l.r T5_6.r.l suffix7177 = some suffix7178 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_4.l.r T5_6.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix7178
  | decide +kernel

theorem ok_root_2_4_6_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_4.l.r T5_6.r.r suffix7178 = some suffix7179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_4.l.r T5_6.r.r ([8370868168059818] ++ tail) = some tail from by
      intro tail
      rfl) suffix7179
  | decide +kernel

theorem ok_root_2_4_6_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_4.l.l T5_6.r.l suffix7179 = some suffix7180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_4.l.l T5_6.r.l ([7549901501599270] ++ tail) = some tail from by
      intro tail
      rfl) suffix7180
  | decide +kernel

theorem ok_root_2_4_6_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_4.l.l T5_6.r.r suffix7180 = some suffix7213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_4.l.l T5_6.r.r ([0, 263, 263, 263, 263, 263, 263, 859, 263, 263, 263, 859, 263, 263, 263, 859, 263, 263, 263, 263, 263, 263, 263, 859, 263, 263, 263, 859, 263, 263, 263, 859, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix7213
  | decide +kernel

theorem ok_root_2_4_6_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_4.l.r T5_6.r.l suffix7213 = some suffix7214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_4.l.r T5_6.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix7214
  | decide +kernel

theorem ok_root_2_4_6_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_4.l.r T5_6.r.r suffix7214 = some suffix7215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_4.l.r T5_6.r.r ([7931818818825406] ++ tail) = some tail from by
      intro tail
      rfl) suffix7215
  | decide +kernel

theorem ok_root_2_4_6_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_4.l.l T5_6.r.l suffix7215 = some suffix7216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_4.l.l T5_6.r.l ([7966857873997462] ++ tail) = some tail from by
      intro tail
      rfl) suffix7216
  | decide +kernel

theorem ok_root_2_4_6_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_4.l.l T5_6.r.r suffix7216 = some suffix7247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_4.l.l T5_6.r.r ([0, 134278041449988094, 263, 21, 297048467942268510, 859, 263, 859, 859, 593548141802823526, 1345407060942003590, 859, 859, 859, 859, 219, 219, 859, 859, 219, 219, 859, 263, 219, 219, 153117997417741774, 1318978554860587642, 219, 219, 859, 859] ++ tail) = some tail from by
      intro tail
      rfl) suffix7247
  | decide +kernel

theorem ok_root_2_4_6_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_4.l.r T5_6.r.l suffix7247 = some suffix7247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_4.l.r T5_6.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7247
  | decide +kernel

theorem ok_root_2_4_6_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_4.l.r T5_6.r.r suffix7247 = some suffix7248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_4.l.r T5_6.r.r ([8818408906181830] ++ tail) = some tail from by
      intro tail
      rfl) suffix7248
  | decide +kernel

theorem ok_root_2_4_6_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_2.r.r T4_4.l.l T5_6.r.l suffix7248 = some suffix7249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_2.r.r T4_4.l.l T5_6.r.l ([7602386521448286] ++ tail) = some tail from by
      intro tail
      rfl) suffix7249
  | decide +kernel

theorem ok_root_2_4_6_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_2.r.r T4_4.l.l T5_6.r.r suffix7249 = some suffix7282 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_2.r.r T4_4.l.l T5_6.r.r ([0, 859, 263, 859, 263, 859, 263, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 263, 859, 263, 859, 263, 859, 263, 859, 219, 859, 859, 751, 751, 859, 859] ++ tail) = some tail from by
      intro tail
      rfl) suffix7282
  | decide +kernel

theorem ok_root_2_4_6_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_2.r.r T4_4.l.r T5_6.r.l suffix7282 = some suffix7283 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_2.r.r T4_4.l.r T5_6.r.l ([7865822594166262] ++ tail) = some tail from by
      intro tail
      rfl) suffix7283
  | decide +kernel

theorem ok_root_2_4_6_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_2.r.r T4_4.l.r T5_6.r.r suffix7283 = some suffix7284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_2.r.r T4_4.l.r T5_6.r.r ([8107140045950494] ++ tail) = some tail from by
      intro tail
      rfl) suffix7284
  | decide +kernel

theorem ok_root_2_4_6_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_2.r.l T4_4.l.l T5_6.r.l suffix7284 = some suffix7285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_2.r.l T4_4.l.l T5_6.r.l ([8011275411950598] ++ tail) = some tail from by
      intro tail
      rfl) suffix7285
  | decide +kernel

theorem ok_root_2_4_6_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_2.r.l T4_4.l.l T5_6.r.r suffix7285 = some suffix7318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_2.r.l T4_4.l.l T5_6.r.r ([0, 263, 263, 21, 263, 263, 263, 859, 263, 219, 219, 859, 859, 219, 219, 859, 263, 219, 219, 21, 855680327538324954, 219, 219, 859, 263, 219, 219, 234183708036073778, 1143910197479191970, 219, 219, 859, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix7318
  | decide +kernel

theorem ok_root_2_4_6_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_2.r.l T4_4.l.r T5_6.r.l suffix7318 = some suffix7319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_2.r.l T4_4.l.r T5_6.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix7319
  | decide +kernel

theorem ok_root_2_4_6_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_2.r.l T4_4.l.r T5_6.r.r suffix7319 = some suffix7320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_2.r.l T4_4.l.r T5_6.r.r ([8854412288903434] ++ tail) = some tail from by
      intro tail
      rfl) suffix7320
  | decide +kernel

theorem ok_root_2_4_6_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_2.r.r T4_4.l.l T5_6.r.l suffix7320 = some suffix7321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_2.r.r T4_4.l.l T5_6.r.l ([7743432208485606] ++ tail) = some tail from by
      intro tail
      rfl) suffix7321
  | decide +kernel

theorem ok_root_2_4_6_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_2.r.r T4_4.l.l T5_6.r.r suffix7321 = some suffix7354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_2.r.r T4_4.l.l T5_6.r.r ([0, 263, 263, 859, 263, 263, 263, 859, 263, 219, 219, 859, 263, 263, 263, 859, 263, 859, 263, 859, 263, 859, 263, 859, 263, 219, 219, 859, 263, 219, 219, 859, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix7354
  | decide +kernel

theorem ok_root_2_4_6_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_2.r.r T4_4.l.r T5_6.r.l suffix7354 = some suffix7355 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_2.r.r T4_4.l.r T5_6.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix7355
  | decide +kernel

theorem ok_root_2_4_6_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_2.r.r T4_4.l.r T5_6.r.r suffix7355 = some suffix7356 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_2.r.r T4_4.l.r T5_6.r.r ([8257256477600474] ++ tail) = some tail from by
      intro tail
      rfl) suffix7356
  | decide +kernel

theorem ok_root_2_4_6_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_2.r.l T4_4.l.l T5_6.r.l suffix7356 = some suffix7357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_2.r.l T4_4.l.l T5_6.r.l ([8318460666490006] ++ tail) = some tail from by
      intro tail
      rfl) suffix7357
  | decide +kernel

theorem ok_root_2_4_6_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_2.r.l T4_4.l.l T5_6.r.r suffix7357 = some suffix7390 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_2.r.l T4_4.l.l T5_6.r.r ([0, 219, 219, 859, 859, 219, 219, 859, 219, 219, 219, 576412381498452730, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix7390
  | decide +kernel

theorem ok_root_2_4_6_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_2.r.l T4_4.l.r T5_6.r.l suffix7390 = some suffix7391 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_2.r.l T4_4.l.r T5_6.r.l ([8441210865773546] ++ tail) = some tail from by
      intro tail
      rfl) suffix7391
  | decide +kernel

theorem ok_root_2_4_6_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_2.r.l T4_4.l.r T5_6.r.r suffix7391 = some suffix7392 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_2.r.l T4_4.l.r T5_6.r.r ([558442048947464370] ++ tail) = some tail from by
      intro tail
      rfl) suffix7392
  | decide +kernel

theorem ok_root_2_4_6_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_2.r.r T4_4.l.l T5_6.r.l suffix7392 = some suffix7425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_2.r.r T4_4.l.l T5_6.r.l ([0, 859, 219, 859, 859, 859, 859, 859, 859, 7857163839205038, 219, 7993305704418814, 859, 7646400977555230, 751, 859, 859, 7905773667380566, 219, 8011137863945446, 859, 7725745608478150, 219, 859, 859, 8011026496392622, 219, 8116390667832614, 859, 7778290573643310, 219, 7905636396092822, 859] ++ tail) = some tail from by
      intro tail
      rfl) suffix7425
  | decide +kernel

theorem ok_root_2_4_6_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_2.r.r T4_4.l.l T5_6.r.r suffix7425 = some suffix7458 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_2.r.r T4_4.l.l T5_6.r.r ([0, 219, 219, 859, 263, 219, 219, 859, 263, 219, 219, 859, 219, 219, 219, 859, 859, 219, 219, 219, 219, 219, 219, 859, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix7458
  | decide +kernel

theorem ok_root_2_4_6_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_2.r.r T4_4.l.r T5_6.r.l suffix7458 = some suffix7459 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_2.r.r T4_4.l.r T5_6.r.l ([8054869497736398] ++ tail) = some tail from by
      intro tail
      rfl) suffix7459
  | decide +kernel

theorem ok_root_2_4_6_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_2.r.r T4_4.l.r T5_6.r.r suffix7459 = some suffix7460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_2.r.r T4_4.l.r T5_6.r.r ([8581845073849234] ++ tail) = some tail from by
      intro tail
      rfl) suffix7460
  | decide +kernel

theorem ok_root_2_4_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.r.v).add T4_4.l.v).add T5_6.r.v) T1_6.r T2_3.r T3_2.r T4_4.l T5_6.r suffix7142 = some suffix7460 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_3.r T3_2.r T4_4.l T5_6.r suffix7143 = some suffix7460
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7284)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7215)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7179)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7177)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7144)
            · exact ok_root_2_4_6_b29_b0
            · exact ok_root_2_4_6_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7178)
            · exact ok_root_2_4_6_b29_b2
            · exact ok_root_2_4_6_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7213)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7180)
            · exact ok_root_2_4_6_b29_b4
            · exact ok_root_2_4_6_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7214)
            · exact ok_root_2_4_6_b29_b6
            · exact ok_root_2_4_6_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7248)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7247)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7216)
            · exact ok_root_2_4_6_b29_b8
            · exact ok_root_2_4_6_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7247)
            · exact ok_root_2_4_6_b29_b10
            · exact ok_root_2_4_6_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7282)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7249)
            · exact ok_root_2_4_6_b29_b12
            · exact ok_root_2_4_6_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7283)
            · exact ok_root_2_4_6_b29_b14
            · exact ok_root_2_4_6_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7356)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7320)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7318)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7285)
            · exact ok_root_2_4_6_b29_b16
            · exact ok_root_2_4_6_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7319)
            · exact ok_root_2_4_6_b29_b18
            · exact ok_root_2_4_6_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7354)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7321)
            · exact ok_root_2_4_6_b29_b20
            · exact ok_root_2_4_6_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7355)
            · exact ok_root_2_4_6_b29_b22
            · exact ok_root_2_4_6_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7392)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7390)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7357)
            · exact ok_root_2_4_6_b29_b24
            · exact ok_root_2_4_6_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7391)
            · exact ok_root_2_4_6_b29_b26
            · exact ok_root_2_4_6_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7458)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7425)
            · exact ok_root_2_4_6_b29_b28
            · exact ok_root_2_4_6_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7459)
            · exact ok_root_2_4_6_b29_b30
            · exact ok_root_2_4_6_b29_b31

theorem ok_root_2_4_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_3.r T3_2.r T4_4.r T5_6.l suffix7460 = some suffix7460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_3.r T3_2.r T4_4.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7460
  | decide +kernel

theorem ok_root_2_4_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_3.r T3_2.r T4_4.r T5_6.r suffix7460 = some suffix7461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_3.r T3_2.r T4_4.r T5_6.r ([7992687532182290] ++ tail) = some tail from by
      intro tail
      rfl) suffix7461
  | decide +kernel

theorem ok_root_2_4_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_3.v).add T3_2.v).add T4_4.v).add T5_6.v) T1_6 T2_3 T3_2 T4_4 T5_6 suffix6866 = some suffix7461 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_3 T3_2 T4_4 T5_6 suffix6867 = some suffix7461
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6970)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6920)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6875)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6875)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6868)
            · exact ok_root_2_4_6_b0
            · exact ok_root_2_4_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6875)
            · exact ok_root_2_4_6_b2
            · exact ok_root_2_4_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6919)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6876)
            · exact ok_root_2_4_6_b4
            · exact ok_root_2_4_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6919)
            · exact ok_root_2_4_6_b6
            · exact ok_root_2_4_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6924)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6924)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6920)
            · exact ok_root_2_4_6_b8
            · exact ok_root_2_4_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6924)
            · exact ok_root_2_4_6_b10
            · exact ok_root_2_4_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6969)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6925)
            · exact ok_root_2_4_6_b12
            · exact ok_root_2_4_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6969)
            · exact ok_root_2_4_6_b14
            · exact ok_root_2_4_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7119)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6994)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6994)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6971)
            · exact ok_root_2_4_6_b16
            · exact ok_root_2_4_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6994)
            · exact ok_root_2_4_6_b18
            · exact ok_root_2_4_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7118)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6995)
            · exact ok_root_2_4_6_b20
            · exact ok_root_2_4_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7118)
            · exact ok_root_2_4_6_b22
            · exact ok_root_2_4_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7133)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7133)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7120)
            · exact ok_root_2_4_6_b24
            · exact ok_root_2_4_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7133)
            · exact ok_root_2_4_6_b26
            · exact ok_root_2_4_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7460)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7142)
            · exact ok_root_2_4_6_b28
            · exact ok_root_2_4_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7460)
            · exact ok_root_2_4_6_b30
            · exact ok_root_2_4_6_b31

theorem ok_root_2_4_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_6.l T2_3.l T3_2.l T4_4.l T5_7.l suffix7462 = some suffix7483 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_6.l T2_3.l T3_2.l T4_4.l T5_7.l ([0, 9, 9, 9, 168526708443055530, 9, 9, 0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 9, 9, 21, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7483
  | decide +kernel

theorem ok_root_2_4_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_6.l T2_3.l T3_2.l T4_4.l T5_7.r suffix7483 = some suffix7484 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_6.l T2_3.l T3_2.l T4_4.l T5_7.r ([3037142834389401694] ++ tail) = some tail from by
      intro tail
      rfl) suffix7484
  | decide +kernel

theorem ok_root_2_4_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_6.l T2_3.l T3_2.l T4_4.r T5_7.l suffix7484 = some suffix7485 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_6.l T2_3.l T3_2.l T4_4.r T5_7.l ([62052708238542530] ++ tail) = some tail from by
      intro tail
      rfl) suffix7485
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_03
