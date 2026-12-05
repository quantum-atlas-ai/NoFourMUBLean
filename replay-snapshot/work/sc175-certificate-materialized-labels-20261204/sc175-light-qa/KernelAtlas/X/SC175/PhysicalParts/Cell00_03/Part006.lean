import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell00_03.Part005

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_3_2 : run_root_8_3 T5_2 suffix6923 = some suffix6924 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_2 ([4024784310954589002] ++ tail) = some tail from by
      intro tail
      rfl) suffix6924
  | decide +kernel

theorem ok_root_8_3_3 : run_root_8_3 T5_3 suffix6924 = some suffix6924 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6924
  | decide +kernel

theorem ok_root_8_3_4 : run_root_8_3 T5_4 suffix6924 = some suffix6924 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6924
  | decide +kernel

theorem ok_root_8_3_5 : run_root_8_3 T5_5 suffix6924 = some suffix6924 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6924
  | decide +kernel

theorem ok_root_8_3_6 : run_root_8_3 T5_6 suffix6924 = some suffix6924 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6924
  | decide +kernel

theorem ok_root_8_3_7 : run_root_8_3 T5_7 suffix6924 = some suffix6924 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6924
  | decide +kernel

theorem ok_root_8_3_8 : run_root_8_3 T5_8 suffix6924 = some suffix6924 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6924
  | decide +kernel

theorem ok_root_8_3_9 : run_root_8_3 T5_9 suffix6924 = some suffix6924 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6924
  | decide +kernel

theorem ok_root_8_3_10 : run_root_8_3 T5_10 suffix6924 = some suffix6924 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6924
  | decide +kernel

theorem ok_root_8_3_11 : run_root_8_3 T5_11 suffix6924 = some suffix6938 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_11 ([0, 2378840896153808070, 2000679505461185742, 2783232623138131046, 2576067263709523070, 1785064871527550062, 1893511829383768986, 1105294281556274326, 1353308765791497130, 0, 1829986896549120818, 2244247470184802954, 1622078301528013974, 1730925357062613770] ++ tail) = some tail from by
      intro tail
      rfl) suffix6938
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix371 = some suffix6938 := by
  have h12 : allH [] run_root_8_3 suffix6938 = some suffix6938 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_3.v).add T3_8.v).add T4_4.v).add v.v) T1_0 T2_3 T3_8 T4_4 v

theorem ok_root_8_4_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_4.l.v).add T5_0.l.v) T1_0.l T2_3.l T3_8.l T4_4.l T5_0.l suffix6939 = some suffix6940 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_4.l.v).add T5_0.l.v) T1_0.l T2_3.l T3_8.l T4_4.l T5_0.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix6940
  | decide +kernel

theorem ok_root_8_4_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_4.l.v).add T5_0.r.v) T1_0.l T2_3.l T3_8.l T4_4.l T5_0.r suffix6940 = some suffix6947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_4.l.v).add T5_0.r.v) T1_0.l T2_3.l T3_8.l T4_4.l T5_0.r ([0, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix6947
  | decide +kernel

theorem ok_root_8_4_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_4.r.v).add T5_0.l.v) T1_0.l T2_3.l T3_8.l T4_4.r T5_0.l suffix6947 = some suffix6947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_4.r.v).add T5_0.l.v) T1_0.l T2_3.l T3_8.l T4_4.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6947
  | decide +kernel

theorem ok_root_8_4_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_4.r.v).add T5_0.r.v) T1_0.l T2_3.l T3_8.l T4_4.r T5_0.r suffix6947 = some suffix6947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_4.r.v).add T5_0.r.v) T1_0.l T2_3.l T3_8.l T4_4.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6947
  | decide +kernel

theorem ok_root_8_4_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_4.l.v).add T5_0.l.v) T1_0.l T2_3.l T3_8.r T4_4.l T5_0.l suffix6947 = some suffix6948 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_4.l.v).add T5_0.l.v) T1_0.l T2_3.l T3_8.r T4_4.l T5_0.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix6948
  | decide +kernel

theorem ok_root_8_4_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_4.l.v).add T5_0.r.v) T1_0.l T2_3.l T3_8.r T4_4.l T5_0.r suffix6948 = some suffix6991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_4.l.v).add T5_0.r.v) T1_0.l T2_3.l T3_8.r T4_4.l T5_0.r ([0, 9, 9, 9, 9, 9, 9, 0, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 9, 9, 0, 107, 107, 107, 107, 9, 9, 9, 107, 107, 107, 107, 107, 107, 9, 107, 55, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix6991
  | decide +kernel

theorem ok_root_8_4_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_4.r.v).add T5_0.l.v) T1_0.l T2_3.l T3_8.r T4_4.r T5_0.l suffix6991 = some suffix6991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_4.r.v).add T5_0.l.v) T1_0.l T2_3.l T3_8.r T4_4.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6991
  | decide +kernel

theorem ok_root_8_4_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_4.r.v).add T5_0.r.v) T1_0.l T2_3.l T3_8.r T4_4.r T5_0.r suffix6991 = some suffix6992 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_4.r.v).add T5_0.r.v) T1_0.l T2_3.l T3_8.r T4_4.r T5_0.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix6992
  | decide +kernel

theorem ok_root_8_4_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_4.l.v).add T5_0.l.v) T1_0.l T2_3.r T3_8.l T4_4.l T5_0.l suffix6992 = some suffix6992 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_4.l.v).add T5_0.l.v) T1_0.l T2_3.r T3_8.l T4_4.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6992
  | decide +kernel

theorem ok_root_8_4_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_4.l.v).add T5_0.r.v) T1_0.l T2_3.r T3_8.l T4_4.l T5_0.r suffix6992 = some suffix6996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_4.l.v).add T5_0.r.v) T1_0.l T2_3.r T3_8.l T4_4.l T5_0.r ([0, 9, 4202025204449531194, 4418039460100420454] ++ tail) = some tail from by
      intro tail
      rfl) suffix6996
  | decide +kernel

theorem ok_root_8_4_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_4.r.v).add T5_0.l.v) T1_0.l T2_3.r T3_8.l T4_4.r T5_0.l suffix6996 = some suffix6996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_4.r.v).add T5_0.l.v) T1_0.l T2_3.r T3_8.l T4_4.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6996
  | decide +kernel

theorem ok_root_8_4_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_4.r.v).add T5_0.r.v) T1_0.l T2_3.r T3_8.l T4_4.r T5_0.r suffix6996 = some suffix6996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_4.r.v).add T5_0.r.v) T1_0.l T2_3.r T3_8.l T4_4.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6996
  | decide +kernel

theorem ok_root_8_4_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_4.l.v).add T5_0.l.v) T1_0.l T2_3.r T3_8.r T4_4.l T5_0.l suffix6996 = some suffix6997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_4.l.v).add T5_0.l.v) T1_0.l T2_3.r T3_8.r T4_4.l T5_0.l ([2721470855630195218] ++ tail) = some tail from by
      intro tail
      rfl) suffix6997
  | decide +kernel

theorem ok_root_8_4_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_4.l.v).add T5_0.r.v) T1_0.l T2_3.r T3_8.r T4_4.l T5_0.r suffix6997 = some suffix7041 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_4.l.v).add T5_0.r.v) T1_0.l T2_3.r T3_8.r T4_4.l T5_0.r ([0, 3571363142236031090, 3188636493398788618, 3341679484458821898, 2793181390540925218, 3517522367971338298, 9, 2432946360117963370, 0, 9, 107, 107, 55, 55, 55, 2918605233651575170, 3197564467980429642, 55, 55, 55, 55, 107, 107, 107, 55, 55, 55, 55, 55, 719, 55, 55, 55, 55, 55, 55, 55, 9, 9, 3323920403561039842, 3805550202784974482, 2900740368421652874, 3332672508181833986, 3360327432521344570] ++ tail) = some tail from by
      intro tail
      rfl) suffix7041
  | decide +kernel

theorem ok_root_8_4_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_4.r.v).add T5_0.l.v) T1_0.l T2_3.r T3_8.r T4_4.r T5_0.l suffix7041 = some suffix7041 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_4.r.v).add T5_0.l.v) T1_0.l T2_3.r T3_8.r T4_4.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7041
  | decide +kernel

theorem ok_root_8_4_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_4.r.v).add T5_0.r.v) T1_0.l T2_3.r T3_8.r T4_4.r T5_0.r suffix7041 = some suffix7042 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_4.r.v).add T5_0.r.v) T1_0.l T2_3.r T3_8.r T4_4.r T5_0.r ([3118763705696617842] ++ tail) = some tail from by
      intro tail
      rfl) suffix7042
  | decide +kernel

theorem ok_root_8_4_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_4.l.v).add T5_0.l.v) T1_0.r T2_3.l T3_8.l T4_4.l T5_0.l suffix7042 = some suffix7043 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_4.l.v).add T5_0.l.v) T1_0.r T2_3.l T3_8.l T4_4.l T5_0.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7043
  | decide +kernel

theorem ok_root_8_4_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_4.l.v).add T5_0.r.v) T1_0.r T2_3.l T3_8.l T4_4.l T5_0.r suffix7043 = some suffix7066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_4.l.v).add T5_0.r.v) T1_0.r T2_3.l T3_8.l T4_4.l T5_0.r ([0, 9, 9, 9, 0, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 9, 9, 9, 2228008271854032498] ++ tail) = some tail from by
      intro tail
      rfl) suffix7066
  | decide +kernel

theorem ok_root_8_4_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_4.r.v).add T5_0.l.v) T1_0.r T2_3.l T3_8.l T4_4.r T5_0.l suffix7066 = some suffix7066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_4.r.v).add T5_0.l.v) T1_0.r T2_3.l T3_8.l T4_4.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7066
  | decide +kernel

theorem ok_root_8_4_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_4.r.v).add T5_0.r.v) T1_0.r T2_3.l T3_8.l T4_4.r T5_0.r suffix7066 = some suffix7066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_4.r.v).add T5_0.r.v) T1_0.r T2_3.l T3_8.l T4_4.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7066
  | decide +kernel

theorem ok_root_8_4_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.r.v).add T4_4.l.v).add T5_0.l.v) T1_0.r T2_3.l T3_8.r T4_4.l T5_0.l suffix7066 = some suffix7067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.r.v).add T4_4.l.v).add T5_0.l.v) T1_0.r T2_3.l T3_8.r T4_4.l T5_0.l ([1830813183832165130] ++ tail) = some tail from by
      intro tail
      rfl) suffix7067
  | decide +kernel

theorem ok_root_8_4_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.r.v).add T4_4.l.v).add T5_0.r.v) T1_0.r T2_3.l T3_8.r T4_4.l T5_0.r suffix7067 = some suffix7190 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.r.v).add T4_4.l.v).add T5_0.r.v) T1_0.r T2_3.l T3_8.r T4_4.l T5_0.r ([0, 9, 9, 9, 9, 0, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 9, 9, 0, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 9, 9, 9, 9, 9, 9, 0, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 9, 970951329489718114, 0, 107, 107, 107, 9, 107, 107, 107, 107, 107, 107, 719, 107, 719, 107, 719, 107, 107, 9, 8116862208977958, 107, 719, 107, 719, 107, 719, 107, 719, 107, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7190
  | decide +kernel

theorem ok_root_8_4_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.r.v).add T4_4.r.v).add T5_0.l.v) T1_0.r T2_3.l T3_8.r T4_4.r T5_0.l suffix7190 = some suffix7190 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.r.v).add T4_4.r.v).add T5_0.l.v) T1_0.r T2_3.l T3_8.r T4_4.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7190
  | decide +kernel

theorem ok_root_8_4_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.r.v).add T4_4.r.v).add T5_0.r.v) T1_0.r T2_3.l T3_8.r T4_4.r T5_0.r suffix7190 = some suffix7191 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.r.v).add T4_4.r.v).add T5_0.r.v) T1_0.r T2_3.l T3_8.r T4_4.r T5_0.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7191
  | decide +kernel

theorem ok_root_8_4_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.l.v).add T4_4.l.v).add T5_0.l.v) T1_0.r T2_3.r T3_8.l T4_4.l T5_0.l suffix7191 = some suffix7192 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.l.v).add T4_4.l.v).add T5_0.l.v) T1_0.r T2_3.r T3_8.l T4_4.l T5_0.l ([2640959756636719338] ++ tail) = some tail from by
      intro tail
      rfl) suffix7192
  | decide +kernel

theorem ok_root_8_4_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.l.v).add T4_4.l.v).add T5_0.r.v) T1_0.r T2_3.r T3_8.l T4_4.l T5_0.r suffix7192 = some suffix7205 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.l.v).add T4_4.l.v).add T5_0.r.v) T1_0.r T2_3.r T3_8.l T4_4.l T5_0.r ([0, 4437736776919937062, 2802825756784367434, 3851935397881549718, 9, 3518339811917681794, 4590081448919969798, 3673442996612657158, 2398240185393796810, 3146425730942890590, 9, 3244609077854048926, 3690965385285898246] ++ tail) = some tail from by
      intro tail
      rfl) suffix7205
  | decide +kernel

theorem ok_root_8_4_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.l.v).add T4_4.r.v).add T5_0.l.v) T1_0.r T2_3.r T3_8.l T4_4.r T5_0.l suffix7205 = some suffix7205 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.l.v).add T4_4.r.v).add T5_0.l.v) T1_0.r T2_3.r T3_8.l T4_4.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7205
  | decide +kernel

theorem ok_root_8_4_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.l.v).add T4_4.r.v).add T5_0.r.v) T1_0.r T2_3.r T3_8.l T4_4.r T5_0.r suffix7205 = some suffix7205 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.l.v).add T4_4.r.v).add T5_0.r.v) T1_0.r T2_3.r T3_8.l T4_4.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7205
  | decide +kernel

theorem ok_root_8_4_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.r.v).add T4_4.l.v).add T5_0.l.v) T1_0.r T2_3.r T3_8.r T4_4.l T5_0.l suffix7205 = some suffix7214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.r.v).add T4_4.l.v).add T5_0.l.v) T1_0.r T2_3.r T3_8.r T4_4.l T5_0.l ([0, 9, 1893327613941484130, 2595405482364446810, 2298185619402926490, 1821656730169182602, 1497450462405536370, 2253694568580077570, 1911429947611564394] ++ tail) = some tail from by
      intro tail
      rfl) suffix7214
  | decide +kernel

theorem ok_root_8_4_0_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.l T3_8.r.l T4_4.l.l T5_0.r.l suffix7215 = some suffix7216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.l T3_8.r.l T4_4.l.l T5_0.r.l ([2379496394062735610] ++ tail) = some tail from by
      intro tail
      rfl) suffix7216
  | decide +kernel

theorem ok_root_8_4_0_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.l T3_8.r.l T4_4.l.l T5_0.r.r suffix7216 = some suffix7249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.l T3_8.r.l T4_4.l.l T5_0.r.r ([0, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107] ++ tail) = some tail from by
      intro tail
      rfl) suffix7249
  | decide +kernel

theorem ok_root_8_4_0_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.l T3_8.r.l T4_4.l.r T5_0.r.l suffix7249 = some suffix7250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.l T3_8.r.l T4_4.l.r T5_0.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7250
  | decide +kernel

theorem ok_root_8_4_0_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.l T3_8.r.l T4_4.l.r T5_0.r.r suffix7250 = some suffix7251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.l T3_8.r.l T4_4.l.r T5_0.r.r ([2875437216920171786] ++ tail) = some tail from by
      intro tail
      rfl) suffix7251
  | decide +kernel

theorem ok_root_8_4_0_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.l T3_8.r.r T4_4.l.l T5_0.r.l suffix7251 = some suffix7252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.l T3_8.r.r T4_4.l.l T5_0.r.l ([1965226989974145634] ++ tail) = some tail from by
      intro tail
      rfl) suffix7252
  | decide +kernel

theorem ok_root_8_4_0_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.l T3_8.r.r T4_4.l.l T5_0.r.r suffix7252 = some suffix7285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.l T3_8.r.r T4_4.l.l T5_0.r.r ([0, 107, 107, 107, 107, 55, 55, 55, 55, 719, 107, 719, 55, 55, 55, 55, 55, 107, 107, 107, 107, 719, 107, 719, 55, 719, 107, 719, 107, 719, 55, 55, 55] ++ tail) = some tail from by
      intro tail
      rfl) suffix7285
  | decide +kernel

theorem ok_root_8_4_0_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.l T3_8.r.r T4_4.l.r T5_0.r.l suffix7285 = some suffix7286 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.l T3_8.r.r T4_4.l.r T5_0.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7286
  | decide +kernel

theorem ok_root_8_4_0_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.l T3_8.r.r T4_4.l.r T5_0.r.r suffix7286 = some suffix7287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.l T3_8.r.r T4_4.l.r T5_0.r.r ([2217911967676413898] ++ tail) = some tail from by
      intro tail
      rfl) suffix7287
  | decide +kernel

theorem ok_root_8_4_0_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.r T3_8.r.l T4_4.l.l T5_0.r.l suffix7287 = some suffix7288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.r T3_8.r.l T4_4.l.l T5_0.r.l ([2982385317089195842] ++ tail) = some tail from by
      intro tail
      rfl) suffix7288
  | decide +kernel

theorem ok_root_8_4_0_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.r T3_8.r.l T4_4.l.l T5_0.r.r suffix7288 = some suffix7319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.r T3_8.r.l T4_4.l.l T5_0.r.r ([0, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 107, 719, 719, 719, 719, 719, 719, 719, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix7319
  | decide +kernel

theorem ok_root_8_4_0_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.r T3_8.r.l T4_4.l.r T5_0.r.l suffix7319 = some suffix7319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.r T3_8.r.l T4_4.l.r T5_0.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7319
  | decide +kernel

theorem ok_root_8_4_0_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.r T3_8.r.l T4_4.l.r T5_0.r.r suffix7319 = some suffix7320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.r T3_8.r.l T4_4.l.r T5_0.r.r ([3789096500173033774] ++ tail) = some tail from by
      intro tail
      rfl) suffix7320
  | decide +kernel

theorem ok_root_8_4_0_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.r T3_8.r.r T4_4.l.l T5_0.r.l suffix7320 = some suffix7321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.r T3_8.r.r T4_4.l.l T5_0.r.l ([2523027165938452818] ++ tail) = some tail from by
      intro tail
      rfl) suffix7321
  | decide +kernel

theorem ok_root_8_4_0_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.r T3_8.r.r T4_4.l.l T5_0.r.r suffix7321 = some suffix7354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.r T3_8.r.r T4_4.l.l T5_0.r.r ([0, 719, 719, 719, 55, 55, 55, 55, 55, 719, 719, 719, 719, 719, 55, 55, 55, 719, 719, 719, 719, 719, 55, 55, 55, 719, 719, 719, 719, 719, 719, 719, 55] ++ tail) = some tail from by
      intro tail
      rfl) suffix7354
  | decide +kernel

theorem ok_root_8_4_0_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.r T3_8.r.r T4_4.l.r T5_0.r.l suffix7354 = some suffix7355 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.r T3_8.r.r T4_4.l.r T5_0.r.l ([2478628499862046642] ++ tail) = some tail from by
      intro tail
      rfl) suffix7355
  | decide +kernel

theorem ok_root_8_4_0_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.r T3_8.r.r T4_4.l.r T5_0.r.r suffix7355 = some suffix7356 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.r T3_8.r.r T4_4.l.r T5_0.r.r ([2928838971967616410] ++ tail) = some tail from by
      intro tail
      rfl) suffix7356
  | decide +kernel

theorem ok_root_8_4_0_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.l T3_8.r.l T4_4.l.l T5_0.r.l suffix7356 = some suffix7357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.l T3_8.r.l T4_4.l.l T5_0.r.l ([1893802130518694106] ++ tail) = some tail from by
      intro tail
      rfl) suffix7357
  | decide +kernel

theorem ok_root_8_4_0_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.l T3_8.r.l T4_4.l.l T5_0.r.r suffix7357 = some suffix7390 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.l T3_8.r.l T4_4.l.l T5_0.r.r ([0, 107, 107, 107, 107, 107, 107, 107, 107, 719, 107, 719, 107, 719, 107, 719, 107, 719, 107, 719, 107, 719, 107, 719, 107, 719, 719, 719, 107, 719, 107, 719, 107] ++ tail) = some tail from by
      intro tail
      rfl) suffix7390
  | decide +kernel

theorem ok_root_8_4_0_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.l T3_8.r.l T4_4.l.r T5_0.r.l suffix7390 = some suffix7391 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.l T3_8.r.l T4_4.l.r T5_0.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7391
  | decide +kernel

theorem ok_root_8_4_0_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.l T3_8.r.l T4_4.l.r T5_0.r.r suffix7391 = some suffix7392 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.l T3_8.r.l T4_4.l.r T5_0.r.r ([2363037688543433770] ++ tail) = some tail from by
      intro tail
      rfl) suffix7392
  | decide +kernel

theorem ok_root_8_4_0_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.l T3_8.r.r T4_4.l.l T5_0.r.l suffix7392 = some suffix7393 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.l T3_8.r.r T4_4.l.l T5_0.r.l ([1407448795652688498] ++ tail) = some tail from by
      intro tail
      rfl) suffix7393
  | decide +kernel

theorem ok_root_8_4_0_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.l T3_8.r.r T4_4.l.l T5_0.r.r suffix7393 = some suffix7426 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.l T3_8.r.r T4_4.l.l T5_0.r.r ([0, 107, 107, 107, 107, 719, 107, 719, 107, 719, 107, 719, 107, 719, 719, 719, 107, 719, 107, 719, 107, 719, 719, 719, 107, 719, 719, 719, 107, 719, 719, 719, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix7426
  | decide +kernel

theorem ok_root_8_4_0_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.l T3_8.r.r T4_4.l.r T5_0.r.l suffix7426 = some suffix7427 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.l T3_8.r.r T4_4.l.r T5_0.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7427
  | decide +kernel

theorem ok_root_8_4_0_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.l T3_8.r.r T4_4.l.r T5_0.r.r suffix7427 = some suffix7428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.l T3_8.r.r T4_4.l.r T5_0.r.r ([1570255118760499130] ++ tail) = some tail from by
      intro tail
      rfl) suffix7428
  | decide +kernel

theorem ok_root_8_4_0_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.r T3_8.r.l T4_4.l.l T5_0.r.l suffix7428 = some suffix7429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.r T3_8.r.l T4_4.l.l T5_0.r.l ([2541907215107110498] ++ tail) = some tail from by
      intro tail
      rfl) suffix7429
  | decide +kernel

theorem ok_root_8_4_0_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.r T3_8.r.l T4_4.l.l T5_0.r.r suffix7429 = some suffix7462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.r T3_8.r.l T4_4.l.l T5_0.r.r ([0, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix7462
  | decide +kernel

theorem ok_root_8_4_0_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.r T3_8.r.l T4_4.l.r T5_0.r.l suffix7462 = some suffix7463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.r T3_8.r.l T4_4.l.r T5_0.r.l ([2578375632093705458] ++ tail) = some tail from by
      intro tail
      rfl) suffix7463
  | decide +kernel

theorem ok_root_8_4_0_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.r T3_8.r.l T4_4.l.r T5_0.r.r suffix7463 = some suffix7464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.r T3_8.r.l T4_4.l.r T5_0.r.r ([3227368083207221334] ++ tail) = some tail from by
      intro tail
      rfl) suffix7464
  | decide +kernel

theorem ok_root_8_4_0_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.r T3_8.r.r T4_4.l.l T5_0.r.l suffix7464 = some suffix7497 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.r T3_8.r.r T4_4.l.l T5_0.r.l ([0, 719, 719, 9, 719, 1767147882876250658, 719, 1803378818236164458, 719, 2370296015769020466, 719, 2361561306419533690, 719, 275, 275, 2136355039850973354, 719, 719, 719, 1776708780725229658, 719, 1488320315417020954, 719, 1560509713411443042, 719, 275, 275, 2136768121215866690, 719, 275, 275, 1893538677224659082, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix7497
  | decide +kernel

theorem ok_root_8_4_0_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.r T3_8.r.r T4_4.l.l T5_0.r.r suffix7497 = some suffix7530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.r T3_8.r.r T4_4.l.l T5_0.r.r ([0, 719, 719, 719, 719, 719, 719, 719, 55, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 275, 719, 719, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix7530
  | decide +kernel

theorem ok_root_8_4_0_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.r T3_8.r.r T4_4.l.r T5_0.r.l suffix7530 = some suffix7531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.r T3_8.r.r T4_4.l.r T5_0.r.l ([2073902349896808306] ++ tail) = some tail from by
      intro tail
      rfl) suffix7531
  | decide +kernel

theorem ok_root_8_4_0_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.r T3_8.r.r T4_4.l.r T5_0.r.r suffix7531 = some suffix7532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.r T3_8.r.r T4_4.l.r T5_0.r.r ([2362484230467482770] ++ tail) = some tail from by
      intro tail
      rfl) suffix7532
  | decide +kernel

theorem ok_root_8_4_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.r.v).add T4_4.l.v).add T5_0.r.v) T1_0.r T2_3.r T3_8.r T4_4.l T5_0.r suffix7214 = some suffix7532 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_3.r T3_8.r T4_4.l T5_0.r suffix7215 = some suffix7532
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7356)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7287)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7251)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7249)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7216)
            · exact ok_root_8_4_0_b29_b0
            · exact ok_root_8_4_0_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7250)
            · exact ok_root_8_4_0_b29_b2
            · exact ok_root_8_4_0_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7285)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7252)
            · exact ok_root_8_4_0_b29_b4
            · exact ok_root_8_4_0_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7286)
            · exact ok_root_8_4_0_b29_b6
            · exact ok_root_8_4_0_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7320)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7319)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7288)
            · exact ok_root_8_4_0_b29_b8
            · exact ok_root_8_4_0_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7319)
            · exact ok_root_8_4_0_b29_b10
            · exact ok_root_8_4_0_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7354)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7321)
            · exact ok_root_8_4_0_b29_b12
            · exact ok_root_8_4_0_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7355)
            · exact ok_root_8_4_0_b29_b14
            · exact ok_root_8_4_0_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7428)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7392)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7390)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7357)
            · exact ok_root_8_4_0_b29_b16
            · exact ok_root_8_4_0_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7391)
            · exact ok_root_8_4_0_b29_b18
            · exact ok_root_8_4_0_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7426)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7393)
            · exact ok_root_8_4_0_b29_b20
            · exact ok_root_8_4_0_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7427)
            · exact ok_root_8_4_0_b29_b22
            · exact ok_root_8_4_0_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7464)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7462)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7429)
            · exact ok_root_8_4_0_b29_b24
            · exact ok_root_8_4_0_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7463)
            · exact ok_root_8_4_0_b29_b26
            · exact ok_root_8_4_0_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7530)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7497)
            · exact ok_root_8_4_0_b29_b28
            · exact ok_root_8_4_0_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7531)
            · exact ok_root_8_4_0_b29_b30
            · exact ok_root_8_4_0_b29_b31

theorem ok_root_8_4_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.r.v).add T4_4.r.v).add T5_0.l.v) T1_0.r T2_3.r T3_8.r T4_4.r T5_0.l suffix7532 = some suffix7532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.r.v).add T4_4.r.v).add T5_0.l.v) T1_0.r T2_3.r T3_8.r T4_4.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7532
  | decide +kernel

theorem ok_root_8_4_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.r.v).add T4_4.r.v).add T5_0.r.v) T1_0.r T2_3.r T3_8.r T4_4.r T5_0.r suffix7532 = some suffix7533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.r.v).add T4_4.r.v).add T5_0.r.v) T1_0.r T2_3.r T3_8.r T4_4.r T5_0.r ([2686963168524211514] ++ tail) = some tail from by
      intro tail
      rfl) suffix7533
  | decide +kernel

theorem ok_root_8_4_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_3.v).add T3_8.v).add T4_4.v).add T5_0.v) T1_0 T2_3 T3_8 T4_4 T5_0 suffix6938 = some suffix7533 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_3 T3_8 T4_4 T5_0 suffix6939 = some suffix7533
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7042)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6992)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6947)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6947)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6940)
            · exact ok_root_8_4_0_b0
            · exact ok_root_8_4_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6947)
            · exact ok_root_8_4_0_b2
            · exact ok_root_8_4_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6991)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6948)
            · exact ok_root_8_4_0_b4
            · exact ok_root_8_4_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6991)
            · exact ok_root_8_4_0_b6
            · exact ok_root_8_4_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6996)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6996)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6992)
            · exact ok_root_8_4_0_b8
            · exact ok_root_8_4_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6996)
            · exact ok_root_8_4_0_b10
            · exact ok_root_8_4_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7041)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6997)
            · exact ok_root_8_4_0_b12
            · exact ok_root_8_4_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7041)
            · exact ok_root_8_4_0_b14
            · exact ok_root_8_4_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7191)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7066)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7066)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7043)
            · exact ok_root_8_4_0_b16
            · exact ok_root_8_4_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7066)
            · exact ok_root_8_4_0_b18
            · exact ok_root_8_4_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7190)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7067)
            · exact ok_root_8_4_0_b20
            · exact ok_root_8_4_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7190)
            · exact ok_root_8_4_0_b22
            · exact ok_root_8_4_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7205)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7205)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7192)
            · exact ok_root_8_4_0_b24
            · exact ok_root_8_4_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7205)
            · exact ok_root_8_4_0_b26
            · exact ok_root_8_4_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7532)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7214)
            · exact ok_root_8_4_0_b28
            · exact ok_root_8_4_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7532)
            · exact ok_root_8_4_0_b30
            · exact ok_root_8_4_0_b31

theorem ok_root_8_4_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_0.l T2_3.l T3_8.l T4_4.l T5_1.l suffix7534 = some suffix7555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_0.l T2_3.l T3_8.l T4_4.l T5_1.l ([0, 21, 21, 21, 4610139460990593174, 21, 21, 0, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 21, 9, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix7555
  | decide +kernel

theorem ok_root_8_4_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_0.l T2_3.l T3_8.l T4_4.l T5_1.r suffix7555 = some suffix7556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_0.l T2_3.l T3_8.l T4_4.l T5_1.r ([4609944493621798210] ++ tail) = some tail from by
      intro tail
      rfl) suffix7556
  | decide +kernel

theorem ok_root_8_4_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_0.l T2_3.l T3_8.l T4_4.r T5_1.l suffix7556 = some suffix7557 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_0.l T2_3.l T3_8.l T4_4.r T5_1.l ([4610051800608920174] ++ tail) = some tail from by
      intro tail
      rfl) suffix7557
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_03
