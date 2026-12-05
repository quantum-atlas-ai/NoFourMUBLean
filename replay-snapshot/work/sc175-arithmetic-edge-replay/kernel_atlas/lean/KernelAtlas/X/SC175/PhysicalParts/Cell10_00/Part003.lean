import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_00.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_7_3 : run_root_3_7 T5_3 suffix1732 = some suffix1883 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_3 ([0, 3520592259373088862, 3273100988422602758, 1, 3637475112211640326, 0, 3511576264016937094, 3317904497173377030, 3164860665502835270, 3066006194288209926, 3664364786351300614, 3772503585051877382, 1, 3092851449666478638, 2723644241252737974, 2769032080916631822, 3462010279853629558, 3236812706449752566, 1, 3475266738595229702, 3173587784098549766, 0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 2795566993111732230, 3645964063582642182, 1, 0, 199, 1, 199, 199, 1, 1, 4321072519011696646, 1, 199, 199, 199, 199, 3871240192663388166, 1, 199, 1, 199, 199, 199, 199, 199, 1, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 3308344084136112134, 3102157715594006534, 2948860247604285446, 0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 2363963870034243590, 3407791703123423238, 3227639436895555590, 3353924034674855942, 3065668076913881094, 2642470985281826830, 0, 1, 1, 3897664484816838662, 1, 3511031816334041094, 3619065224997167110, 1, 1, 3173753514773033694, 0, 2885646284548023110, 2588835318945084014, 1994553682253968458, 1941047064985071926, 3138019387080233046, 2777766601404994070, 2831977205732995078, 3119552496892178438] ++ tail) = some tail from by
      intro tail
      rfl) suffix1883
  | decide +kernel

theorem ok_root_3_7_4 : run_root_3_7 T5_4 suffix1883 = some suffix1884 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_4 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1884
  | decide +kernel

theorem ok_root_3_7_5 : run_root_3_7 T5_5 suffix1884 = some suffix1884 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1884
  | decide +kernel

theorem ok_root_3_7_6 : run_root_3_7 T5_6 suffix1884 = some suffix1884 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1884
  | decide +kernel

theorem ok_root_3_7_7 : run_root_3_7 T5_7 suffix1884 = some suffix1884 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1884
  | decide +kernel

theorem ok_root_3_7_8 : run_root_3_7 T5_8 suffix1884 = some suffix1884 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1884
  | decide +kernel

theorem ok_root_3_7_9 : run_root_3_7 T5_9 suffix1884 = some suffix1884 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1884
  | decide +kernel

theorem ok_root_3_7_10 : run_root_3_7 T5_10 suffix1884 = some suffix1884 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1884
  | decide +kernel

theorem ok_root_3_7_11 : run_root_3_7 T5_11 suffix1884 = some suffix1884 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1884
  | decide +kernel

theorem ok_root_3_7 : run_root_3 T4_7 suffix1275 = some suffix1884 := by
  have h12 : allH [] run_root_3_7 suffix1884 = some suffix1884 := rfl
  have h11 := prepend (f := run_root_3_7) ok_root_3_7_11 h12
  have h10 := prepend (f := run_root_3_7) ok_root_3_7_10 h11
  have h9 := prepend (f := run_root_3_7) ok_root_3_7_9 h10
  have h8 := prepend (f := run_root_3_7) ok_root_3_7_8 h9
  have h7 := prepend (f := run_root_3_7) ok_root_3_7_7 h8
  have h6 := prepend (f := run_root_3_7) ok_root_3_7_6 h7
  have h5 := prepend (f := run_root_3_7) ok_root_3_7_5 h6
  have h4 := prepend (f := run_root_3_7) ok_root_3_7_4 h5
  have h3 := prepend (f := run_root_3_7) ok_root_3_7_3 h4
  have h2 := prepend (f := run_root_3_7) ok_root_3_7_2 h3
  have h1 := prepend (f := run_root_3_7) ok_root_3_7_1 h2
  have h0 := prepend (f := run_root_3_7) ok_root_3_7_0 h1
  exact h0

noncomputable def run_root_3_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_0.v).add T3_3.v).add T4_8.v).add v.v) T1_10 T2_0 T3_3 T4_8 v

theorem ok_root_3_8_0 : run_root_3_8 T5_0 suffix1884 = some suffix1884 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_8 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1884
  | decide +kernel

theorem ok_root_3_8_1 : run_root_3_8 T5_1 suffix1884 = some suffix1885 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_8 T5_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1885
  | decide +kernel

theorem ok_root_3_8_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_0.l T3_3.l T4_8.l T5_2.l suffix1886 = some suffix1887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_0.l T3_3.l T4_8.l T5_2.l ([2776988509125581282] ++ tail) = some tail from by
      intro tail
      rfl) suffix1887
  | decide +kernel

theorem ok_root_3_8_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_0.l T3_3.l T4_8.l T5_2.r suffix1887 = some suffix1896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_0.l T3_3.l T4_8.l T5_2.r ([0, 9, 2732312791755196202, 2137846875255536034, 9, 3218384969606047178, 9, 2435215953535510346, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1896
  | decide +kernel

theorem ok_root_3_8_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_0.l T3_3.l T4_8.r T5_2.l suffix1896 = some suffix1896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_0.l T3_3.l T4_8.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1896
  | decide +kernel

theorem ok_root_3_8_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_0.l T3_3.l T4_8.r T5_2.r suffix1896 = some suffix1897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_0.l T3_3.l T4_8.r T5_2.r ([1255072401121614378] ++ tail) = some tail from by
      intro tail
      rfl) suffix1897
  | decide +kernel

theorem ok_root_3_8_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_0.l T3_3.r T4_8.l T5_2.l suffix1897 = some suffix1897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_0.l T3_3.r T4_8.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1897
  | decide +kernel

theorem ok_root_3_8_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_0.l T3_3.r T4_8.l T5_2.r suffix1897 = some suffix1898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_0.l T3_3.r T4_8.l T5_2.r ([3101063436789933258] ++ tail) = some tail from by
      intro tail
      rfl) suffix1898
  | decide +kernel

theorem ok_root_3_8_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_0.l T3_3.r T4_8.r T5_2.l suffix1898 = some suffix1898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_0.l T3_3.r T4_8.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1898
  | decide +kernel

theorem ok_root_3_8_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_0.l T3_3.r T4_8.r T5_2.r suffix1898 = some suffix1899 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_0.l T3_3.r T4_8.r T5_2.r ([2308316562479773706] ++ tail) = some tail from by
      intro tail
      rfl) suffix1899
  | decide +kernel

theorem ok_root_3_8_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_0.r T3_3.l T4_8.l T5_2.l suffix1899 = some suffix1899 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_0.r T3_3.l T4_8.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1899
  | decide +kernel

theorem ok_root_3_8_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_0.r T3_3.l T4_8.l T5_2.r suffix1899 = some suffix1900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_0.r T3_3.l T4_8.l T5_2.r ([1966894369023412114] ++ tail) = some tail from by
      intro tail
      rfl) suffix1900
  | decide +kernel

theorem ok_root_3_8_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_0.r T3_3.l T4_8.r T5_2.l suffix1900 = some suffix1900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_0.r T3_3.l T4_8.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1900
  | decide +kernel

theorem ok_root_3_8_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_0.r T3_3.l T4_8.r T5_2.r suffix1900 = some suffix1900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_0.r T3_3.l T4_8.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1900
  | decide +kernel

theorem ok_root_3_8_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_0.r T3_3.r T4_8.l T5_2.l suffix1900 = some suffix1900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_0.r T3_3.r T4_8.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1900
  | decide +kernel

theorem ok_root_3_8_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_0.r T3_3.r T4_8.l T5_2.r suffix1900 = some suffix1901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_0.r T3_3.r T4_8.l T5_2.r ([2687197708088378642] ++ tail) = some tail from by
      intro tail
      rfl) suffix1901
  | decide +kernel

theorem ok_root_3_8_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_0.r T3_3.r T4_8.r T5_2.l suffix1901 = some suffix1901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_0.r T3_3.r T4_8.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1901
  | decide +kernel

theorem ok_root_3_8_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_0.r T3_3.r T4_8.r T5_2.r suffix1901 = some suffix1901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_0.r T3_3.r T4_8.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1901
  | decide +kernel

theorem ok_root_3_8_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_0.l T3_3.l T4_8.l T5_2.l suffix1901 = some suffix1910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_0.l T3_3.l T4_8.l T5_2.l ([0, 9, 9, 2758236179231939354, 2443002226721954714, 3253245144668838402, 9, 2236521584217348930, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1910
  | decide +kernel

theorem ok_root_3_8_2_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.l.l T5_2.r.l suffix1911 = some suffix1912 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.l.l T5_2.r.l ([2758833527746697562] ++ tail) = some tail from by
      intro tail
      rfl) suffix1912
  | decide +kernel

theorem ok_root_3_8_2_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.l.l T5_2.r.r suffix1912 = some suffix1945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.l.l T5_2.r.r ([0, 2813175352351684602, 479, 2524910032345725306, 479, 9, 479, 9, 479, 2579216792653318114, 2534295145362786058, 2291039219013704026, 2201125530136406162, 9, 2876366407012460098, 9, 2642214410945456042, 199, 199, 2461701548406118930, 479, 199, 199, 811, 479, 199, 199, 2173893032532408810, 199, 199, 199, 811, 811] ++ tail) = some tail from by
      intro tail
      rfl) suffix1945
  | decide +kernel

theorem ok_root_3_8_2_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.l.r T5_2.r.l suffix1945 = some suffix1946 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.l.r T5_2.r.l ([2299405317055716154] ++ tail) = some tail from by
      intro tail
      rfl) suffix1946
  | decide +kernel

theorem ok_root_3_8_2_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.l.r T5_2.r.r suffix1946 = some suffix1947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.l.r T5_2.r.r ([1939504151654578882] ++ tail) = some tail from by
      intro tail
      rfl) suffix1947
  | decide +kernel

theorem ok_root_3_8_2_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.l.l T5_2.r.l suffix1947 = some suffix1948 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.l.l T5_2.r.l ([3226838616295168002] ++ tail) = some tail from by
      intro tail
      rfl) suffix1948
  | decide +kernel

theorem ok_root_3_8_2_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.l.l T5_2.r.r suffix1948 = some suffix1978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.l.l T5_2.r.r ([0, 811, 811, 811, 811, 811, 811, 811, 811, 811, 811, 811, 811, 811, 811, 811, 811, 811, 811, 811, 811, 811, 811, 811, 811, 811, 811, 811, 811, 811] ++ tail) = some tail from by
      intro tail
      rfl) suffix1978
  | decide +kernel

theorem ok_root_3_8_2_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.l.r T5_2.r.l suffix1978 = some suffix1979 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.l.r T5_2.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1979
  | decide +kernel

theorem ok_root_3_8_2_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.l.r T5_2.r.r suffix1979 = some suffix1980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.l.r T5_2.r.r ([2776584498731997378] ++ tail) = some tail from by
      intro tail
      rfl) suffix1980
  | decide +kernel

theorem ok_root_3_8_2_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.l.l T5_2.r.l suffix1980 = some suffix1981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.l.l T5_2.r.l ([2345029612164012330] ++ tail) = some tail from by
      intro tail
      rfl) suffix1981
  | decide +kernel

theorem ok_root_3_8_2_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.l.l T5_2.r.r suffix1981 = some suffix1982 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.l.l T5_2.r.r ([2228155923843000234] ++ tail) = some tail from by
      intro tail
      rfl) suffix1982
  | decide +kernel

theorem ok_root_3_8_2_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.l.r T5_2.r.l suffix1982 = some suffix1983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.l.r T5_2.r.l ([1840574175606405898] ++ tail) = some tail from by
      intro tail
      rfl) suffix1983
  | decide +kernel

theorem ok_root_3_8_2_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.l.r T5_2.r.r suffix1983 = some suffix1984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.l.r T5_2.r.r ([1417697296279984770] ++ tail) = some tail from by
      intro tail
      rfl) suffix1984
  | decide +kernel

theorem ok_root_3_8_2_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.l.l T5_2.r.l suffix1984 = some suffix1985 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.l.l T5_2.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1985
  | decide +kernel

theorem ok_root_3_8_2_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.l.l T5_2.r.r suffix1985 = some suffix1986 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.l.l T5_2.r.r ([2885320829843260922] ++ tail) = some tail from by
      intro tail
      rfl) suffix1986
  | decide +kernel

theorem ok_root_3_8_2_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.l.r T5_2.r.l suffix1986 = some suffix1987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.l.r T5_2.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1987
  | decide +kernel

theorem ok_root_3_8_2_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.l.r T5_2.r.r suffix1987 = some suffix1988 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.l.r T5_2.r.r ([2362850866044459130] ++ tail) = some tail from by
      intro tail
      rfl) suffix1988
  | decide +kernel

theorem ok_root_3_8_2_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.l.l T5_2.r.l suffix1988 = some suffix2021 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.l.l T5_2.r.l ([0, 199, 199, 671, 199, 671, 199, 671, 671, 199, 199, 671, 199, 671, 199, 671, 199, 199, 199, 671, 199, 199, 199, 671, 199, 199, 199, 671, 199, 199, 199, 671, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix2021
  | decide +kernel

theorem ok_root_3_8_2_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.l.l T5_2.r.r suffix2021 = some suffix2054 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.l.l T5_2.r.r ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix2054
  | decide +kernel

theorem ok_root_3_8_2_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.l.r T5_2.r.l suffix2054 = some suffix2055 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.l.r T5_2.r.l ([2208920564905548786] ++ tail) = some tail from by
      intro tail
      rfl) suffix2055
  | decide +kernel

theorem ok_root_3_8_2_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.l.r T5_2.r.r suffix2055 = some suffix2088 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.l.r T5_2.r.r ([0, 2011060896410901598, 479, 1740818908169903374, 1227698830233837070, 811, 479, 2253912580697365510, 1992844522618363006, 1534285712537443550, 199, 1281961507457867166, 539373198244847350, 811, 199, 1921094379737455702, 1525085312642981110, 199, 199, 1650501097162284454, 1015713692290916142, 199, 199, 2208604343366589574, 1893414113757896022, 199, 199, 1115108951134838374, 259873742644166654, 199, 199, 1821769386646576366, 1317612570433035766] ++ tail) = some tail from by
      intro tail
      rfl) suffix2088
  | decide +kernel

theorem ok_root_3_8_2_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.l.l T5_2.r.l suffix2088 = some suffix2118 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.l.l T5_2.r.l ([0, 671, 671, 671, 671, 671, 671, 671, 671, 199, 671, 671, 671, 671, 671, 199, 671, 671, 671, 671, 671, 671, 671, 199, 671, 199, 671, 671, 671, 671] ++ tail) = some tail from by
      intro tail
      rfl) suffix2118
  | decide +kernel

theorem ok_root_3_8_2_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.l.l T5_2.r.r suffix2118 = some suffix2151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.l.l T5_2.r.r ([0, 199, 199, 671, 199, 671, 811, 811, 811, 199, 199, 199, 199, 671, 199, 671, 811, 199, 199, 199, 199, 199, 199, 671, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix2151
  | decide +kernel

theorem ok_root_3_8_2_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.l.r T5_2.r.l suffix2151 = some suffix2152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.l.r T5_2.r.l ([2865988722438970018] ++ tail) = some tail from by
      intro tail
      rfl) suffix2152
  | decide +kernel

theorem ok_root_3_8_2_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.l.r T5_2.r.r suffix2152 = some suffix2185 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.l.r T5_2.r.r ([0, 811, 811, 811, 811, 811, 811, 811, 811, 671, 811, 811, 811, 671, 811, 811, 811, 671, 199, 811, 811, 671, 811, 811, 811, 199, 199, 671, 811, 671, 199, 671, 811] ++ tail) = some tail from by
      intro tail
      rfl) suffix2185
  | decide +kernel

theorem ok_root_3_8_2_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_8.l.l T5_2.r.l suffix2185 = some suffix2186 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_8.l.l T5_2.r.l ([2029672351469820562] ++ tail) = some tail from by
      intro tail
      rfl) suffix2186
  | decide +kernel

theorem ok_root_3_8_2_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_8.l.l T5_2.r.r suffix2186 = some suffix2219 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_8.l.l T5_2.r.r ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix2219
  | decide +kernel

theorem ok_root_3_8_2_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_8.l.r T5_2.r.l suffix2219 = some suffix2220 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_8.l.r T5_2.r.l ([1462131481735437494] ++ tail) = some tail from by
      intro tail
      rfl) suffix2220
  | decide +kernel

theorem ok_root_3_8_2_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_8.l.r T5_2.r.r suffix2220 = some suffix2247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_8.l.r T5_2.r.r ([0, 1088978667155307734, 199, 21, 671, 199, 1507290503052352678, 1034830116078984470, 21, 671, 1309865802682460770, 21, 199, 199, 21, 21, 199, 199, 671, 199, 199, 199, 21, 199, 199, 671, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2247
  | decide +kernel

theorem ok_root_3_8_2_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_8.l.l T5_2.r.l suffix2247 = some suffix2248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_8.l.l T5_2.r.l ([2848773544539355250] ++ tail) = some tail from by
      intro tail
      rfl) suffix2248
  | decide +kernel

theorem ok_root_3_8_2_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_8.l.l T5_2.r.r suffix2248 = some suffix2281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_8.l.l T5_2.r.r ([0, 199, 199, 199, 199, 671, 199, 671, 671, 199, 199, 671, 199, 671, 671, 671, 671, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix2281
  | decide +kernel

theorem ok_root_3_8_2_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_8.l.r T5_2.r.l suffix2281 = some suffix2282 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_8.l.r T5_2.r.l ([2398317348764523146] ++ tail) = some tail from by
      intro tail
      rfl) suffix2282
  | decide +kernel

theorem ok_root_3_8_2_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_8.l.r T5_2.r.r suffix2282 = some suffix2315 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_8.l.r T5_2.r.r ([0, 671, 811, 811, 811, 671, 811, 811, 811, 671, 811, 811, 811, 671, 671, 671, 811, 199, 199, 671, 671, 671, 199, 671, 671, 199, 199, 671, 671, 671, 199, 671, 671] ++ tail) = some tail from by
      intro tail
      rfl) suffix2315
  | decide +kernel

theorem ok_root_3_8_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.r T2_0.l T3_3.l T4_8.l T5_2.r suffix1910 = some suffix2315 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_0.l T3_3.l T4_8.l T5_2.r suffix1911 = some suffix2315
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1988)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1980)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1947)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1945)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1912)
            · exact ok_root_3_8_2_b17_b0
            · exact ok_root_3_8_2_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1946)
            · exact ok_root_3_8_2_b17_b2
            · exact ok_root_3_8_2_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1978)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1948)
            · exact ok_root_3_8_2_b17_b4
            · exact ok_root_3_8_2_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1979)
            · exact ok_root_3_8_2_b17_b6
            · exact ok_root_3_8_2_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1984)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1982)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1981)
            · exact ok_root_3_8_2_b17_b8
            · exact ok_root_3_8_2_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1983)
            · exact ok_root_3_8_2_b17_b10
            · exact ok_root_3_8_2_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1986)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1985)
            · exact ok_root_3_8_2_b17_b12
            · exact ok_root_3_8_2_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1987)
            · exact ok_root_3_8_2_b17_b14
            · exact ok_root_3_8_2_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2185)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2088)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2054)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2021)
            · exact ok_root_3_8_2_b17_b16
            · exact ok_root_3_8_2_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2055)
            · exact ok_root_3_8_2_b17_b18
            · exact ok_root_3_8_2_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2151)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2118)
            · exact ok_root_3_8_2_b17_b20
            · exact ok_root_3_8_2_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2152)
            · exact ok_root_3_8_2_b17_b22
            · exact ok_root_3_8_2_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2247)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2219)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2186)
            · exact ok_root_3_8_2_b17_b24
            · exact ok_root_3_8_2_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2220)
            · exact ok_root_3_8_2_b17_b26
            · exact ok_root_3_8_2_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2281)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2248)
            · exact ok_root_3_8_2_b17_b28
            · exact ok_root_3_8_2_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2282)
            · exact ok_root_3_8_2_b17_b30
            · exact ok_root_3_8_2_b17_b31

theorem ok_root_3_8_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_0.l T3_3.l T4_8.r T5_2.l suffix2315 = some suffix2316 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_0.l T3_3.l T4_8.r T5_2.l ([1947712087232879498] ++ tail) = some tail from by
      intro tail
      rfl) suffix2316
  | decide +kernel

theorem ok_root_3_8_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_0.l T3_3.l T4_8.r T5_2.r suffix2316 = some suffix2329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_0.l T3_3.l T4_8.r T5_2.r ([0, 1317885146438835358, 2173032479772908298, 1723278781961247466, 1866682623997254766, 1141867232901471654, 2451763513236921194, 2154552515062930370, 1749360859060116598, 7896258211651278, 1974926769681079258, 1416761873801419870, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2329
  | decide +kernel

theorem ok_root_3_8_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_0.l T3_3.r T4_8.l T5_2.l suffix2329 = some suffix2332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_0.l T3_3.r T4_8.l T5_2.l ([0, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2332
  | decide +kernel

theorem ok_root_3_8_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.r T2_0.l T3_3.r T4_8.l T5_2.r suffix2332 = some suffix2435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.r T2_0.l T3_3.r T4_8.l T5_2.r ([0, 9, 3753566250061743202, 9, 3343563256031164202, 9, 9, 3425409814977070154, 9, 9, 3779788129209702202, 4095048778960159818, 3423960147540580706, 0, 811, 811, 811, 811, 811, 811, 811, 811, 811, 811, 811, 811, 811, 811, 811, 811, 811, 811, 811, 811, 671, 671, 671, 811, 671, 811, 811, 811, 4481896844088386190, 4067407778191873522, 3406780308430714546, 0, 671, 811, 671, 811, 811, 811, 671, 811, 671, 671, 811, 811, 671, 199, 671, 671, 671, 671, 671, 671, 671, 671, 671, 671, 671, 671, 671, 671, 9, 0, 671, 811, 811, 811, 811, 811, 811, 811, 671, 671, 671, 671, 671, 671, 671, 811, 671, 671, 671, 671, 671, 671, 671, 9, 4086524853721145894, 9, 3635989420094494066] ++ tail) = some tail from by
      intro tail
      rfl) suffix2435
  | decide +kernel

theorem ok_root_3_8_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_0.l T3_3.r T4_8.r T5_2.l suffix2435 = some suffix2436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_0.l T3_3.r T4_8.r T5_2.l ([2694667424929684122] ++ tail) = some tail from by
      intro tail
      rfl) suffix2436
  | decide +kernel

theorem ok_root_3_8_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_0.l T3_3.r T4_8.r T5_2.r suffix2436 = some suffix2448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_0.l T3_3.r T4_8.r T5_2.r ([0, 9, 9, 9, 2910585515239545402, 2397421774372346714, 3581010643173513410, 9, 2478969279735822858, 1965603477845449610, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2448
  | decide +kernel

theorem ok_root_3_8_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_0.r T3_3.l T4_8.l T5_2.l suffix2448 = some suffix2449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_0.r T3_3.l T4_8.l T5_2.l ([1669278561675381498] ++ tail) = some tail from by
      intro tail
      rfl) suffix2449
  | decide +kernel

theorem ok_root_3_8_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.r T2_0.r T3_3.l T4_8.l T5_2.r suffix2449 = some suffix2462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.r T2_0.r T3_3.l T4_8.l T5_2.r ([0, 1931045891492161498, 2498231163854620274, 1984961544216455266, 1498753104082266666, 1282888184805501138, 8783053087706182, 2299976023528556618, 2246152729999124114, 1822550834975357538, 1462724316072462706, 1886045079406380826, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2462
  | decide +kernel

theorem ok_root_3_8_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_0.r T3_3.l T4_8.r T5_2.l suffix2462 = some suffix2462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_0.r T3_3.l T4_8.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2462
  | decide +kernel

theorem ok_root_3_8_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_0.r T3_3.l T4_8.r T5_2.r suffix2462 = some suffix2463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_0.r T3_3.l T4_8.r T5_2.r ([7689464253254402] ++ tail) = some tail from by
      intro tail
      rfl) suffix2463
  | decide +kernel

theorem ok_root_3_8_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_0.r T3_3.r T4_8.l T5_2.l suffix2463 = some suffix2464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_0.r T3_3.r T4_8.l T5_2.l ([2578477938204068090] ++ tail) = some tail from by
      intro tail
      rfl) suffix2464
  | decide +kernel

theorem ok_root_3_8_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.r T2_0.r T3_3.r T4_8.l T5_2.r suffix2464 = some suffix2476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.r T2_0.r T3_3.r T4_8.l T5_2.r ([0, 9, 9, 9, 3002352847386772586, 9, 2533882004279396114, 3681991796895785486, 9, 2507255955144803690, 2056957565435881290, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2476
  | decide +kernel

theorem ok_root_3_8_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_0.r T3_3.r T4_8.r T5_2.l suffix2476 = some suffix2476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_0.r T3_3.r T4_8.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2476
  | decide +kernel

theorem ok_root_3_8_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_0.r T3_3.r T4_8.r T5_2.r suffix2476 = some suffix2479 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_0.r T3_3.r T4_8.r T5_2.r ([0, 1939293114141940146, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2479
  | decide +kernel

theorem ok_root_3_8_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_0.v).add T3_3.v).add T4_8.v).add T5_2.v) T1_10 T2_0 T3_3 T4_8 T5_2 suffix1885 = some suffix2479 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_0 T3_3 T4_8 T5_2 suffix1886 = some suffix2479
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1901)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1899)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1897)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1896)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1887)
            · exact ok_root_3_8_2_b0
            · exact ok_root_3_8_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1896)
            · exact ok_root_3_8_2_b2
            · exact ok_root_3_8_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1898)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1897)
            · exact ok_root_3_8_2_b4
            · exact ok_root_3_8_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1898)
            · exact ok_root_3_8_2_b6
            · exact ok_root_3_8_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1900)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1900)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1899)
            · exact ok_root_3_8_2_b8
            · exact ok_root_3_8_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1900)
            · exact ok_root_3_8_2_b10
            · exact ok_root_3_8_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1901)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1900)
            · exact ok_root_3_8_2_b12
            · exact ok_root_3_8_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1901)
            · exact ok_root_3_8_2_b14
            · exact ok_root_3_8_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2448)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2329)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2315)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1910)
            · exact ok_root_3_8_2_b16
            · exact ok_root_3_8_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2316)
            · exact ok_root_3_8_2_b18
            · exact ok_root_3_8_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2435)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2332)
            · exact ok_root_3_8_2_b20
            · exact ok_root_3_8_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2436)
            · exact ok_root_3_8_2_b22
            · exact ok_root_3_8_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2463)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2462)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2449)
            · exact ok_root_3_8_2_b24
            · exact ok_root_3_8_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2462)
            · exact ok_root_3_8_2_b26
            · exact ok_root_3_8_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2476)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2464)
            · exact ok_root_3_8_2_b28
            · exact ok_root_3_8_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2476)
            · exact ok_root_3_8_2_b30
            · exact ok_root_3_8_2_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_00
