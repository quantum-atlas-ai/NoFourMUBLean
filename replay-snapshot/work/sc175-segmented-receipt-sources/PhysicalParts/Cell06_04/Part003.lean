import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_04.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_3_8 : run_root_3_3 T5_8 suffix1888 = some suffix1889 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_8 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1889
  | decide +kernel

theorem ok_root_3_3_9 : run_root_3_3 T5_9 suffix1889 = some suffix1889 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1889
  | decide +kernel

theorem ok_root_3_3_10 : run_root_3_3 T5_10 suffix1889 = some suffix1889 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1889
  | decide +kernel

theorem ok_root_3_3_11 : run_root_3_3 T5_11 suffix1889 = some suffix1889 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1889
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix1282 = some suffix1889 := by
  have h12 : allH [] run_root_3_3 suffix1889 = some suffix1889 := rfl
  have h11 := prepend (f := run_root_3_3) ok_root_3_3_11 h12
  have h10 := prepend (f := run_root_3_3) ok_root_3_3_10 h11
  have h9 := prepend (f := run_root_3_3) ok_root_3_3_9 h10
  have h8 := prepend (f := run_root_3_3) ok_root_3_3_8 h9
  have h7 := prepend (f := run_root_3_3) ok_root_3_3_7 h8
  have h6 := prepend (f := run_root_3_3) ok_root_3_3_6 h7
  have h5 := prepend (f := run_root_3_3) ok_root_3_3_5 h6
  have h4 := prepend (f := run_root_3_3) ok_root_3_3_4 h5
  have h3 := prepend (f := run_root_3_3) ok_root_3_3_3 h4
  have h2 := prepend (f := run_root_3_3) ok_root_3_3_2 h3
  have h1 := prepend (f := run_root_3_3) ok_root_3_3_1 h2
  have h0 := prepend (f := run_root_3_3) ok_root_3_3_0 h1
  exact h0

noncomputable def run_root_3_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_4.v).add T3_3.v).add T4_4.v).add v.v) T1_6 T2_4 T3_3 T4_4 v

theorem ok_root_3_4_0 : run_root_3_4 T5_0 suffix1889 = some suffix1889 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1889
  | decide +kernel

theorem ok_root_3_4_1 : run_root_3_4 T5_1 suffix1889 = some suffix1889 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1889
  | decide +kernel

theorem ok_root_3_4_2 : run_root_3_4 T5_2 suffix1889 = some suffix1889 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1889
  | decide +kernel

theorem ok_root_3_4_3 : run_root_3_4 T5_3 suffix1889 = some suffix1889 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1889
  | decide +kernel

theorem ok_root_3_4_4 : run_root_3_4 T5_4 suffix1889 = some suffix1889 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1889
  | decide +kernel

theorem ok_root_3_4_5 : run_root_3_4 T5_5 suffix1889 = some suffix1890 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_5 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1890
  | decide +kernel

theorem ok_root_3_4_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_4.l T3_3.l T4_4.l T5_6.l suffix1891 = some suffix1892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_4.l T3_3.l T4_4.l T5_6.l ([367573809332822014] ++ tail) = some tail from by
      intro tail
      rfl) suffix1892
  | decide +kernel

theorem ok_root_3_4_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_4.l T3_3.l T4_4.l T5_6.r suffix1892 = some suffix1901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_4.l T3_3.l T4_4.l T5_6.r ([0, 1, 1407148799444393822, 727790801228472318, 1, 1460796591383322622, 1, 1830504456106548830, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1901
  | decide +kernel

theorem ok_root_3_4_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_4.l T3_3.l T4_4.r T5_6.l suffix1901 = some suffix1901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_4.l T3_3.l T4_4.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1901
  | decide +kernel

theorem ok_root_3_4_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_4.l T3_3.l T4_4.r T5_6.r suffix1901 = some suffix1902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_4.l T3_3.l T4_4.r T5_6.r ([322668186968797182] ++ tail) = some tail from by
      intro tail
      rfl) suffix1902
  | decide +kernel

theorem ok_root_3_4_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_4.l T3_3.r T4_4.l T5_6.l suffix1902 = some suffix1902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_4.l T3_3.r T4_4.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1902
  | decide +kernel

theorem ok_root_3_4_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.r.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_4.l T3_3.r T4_4.l T5_6.r suffix1902 = some suffix1903 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.r.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_4.l T3_3.r T4_4.l T5_6.r ([1505550880408920062] ++ tail) = some tail from by
      intro tail
      rfl) suffix1903
  | decide +kernel

theorem ok_root_3_4_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_4.l T3_3.r T4_4.r T5_6.l suffix1903 = some suffix1903 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_4.l T3_3.r T4_4.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1903
  | decide +kernel

theorem ok_root_3_4_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_4.l T3_3.r T4_4.r T5_6.r suffix1903 = some suffix1904 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_4.l T3_3.r T4_4.r T5_6.r ([538208607525253118] ++ tail) = some tail from by
      intro tail
      rfl) suffix1904
  | decide +kernel

theorem ok_root_3_4_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_4.r T3_3.l T4_4.l T5_6.l suffix1904 = some suffix1904 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_4.r T3_3.l T4_4.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1904
  | decide +kernel

theorem ok_root_3_4_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.l.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_4.r T3_3.l T4_4.l T5_6.r suffix1904 = some suffix1905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.l.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_4.r T3_3.l T4_4.l T5_6.r ([2127767741229178766] ++ tail) = some tail from by
      intro tail
      rfl) suffix1905
  | decide +kernel

theorem ok_root_3_4_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_4.r T3_3.l T4_4.r T5_6.l suffix1905 = some suffix1905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_4.r T3_3.l T4_4.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1905
  | decide +kernel

theorem ok_root_3_4_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_4.r T3_3.l T4_4.r T5_6.r suffix1905 = some suffix1905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_4.r T3_3.l T4_4.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1905
  | decide +kernel

theorem ok_root_3_4_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_4.r T3_3.r T4_4.l T5_6.l suffix1905 = some suffix1905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_4.r T3_3.r T4_4.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1905
  | decide +kernel

theorem ok_root_3_4_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.r.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_4.r T3_3.r T4_4.l T5_6.r suffix1905 = some suffix1906 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.r.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_4.r T3_3.r T4_4.l T5_6.r ([2154095134462156798] ++ tail) = some tail from by
      intro tail
      rfl) suffix1906
  | decide +kernel

theorem ok_root_3_4_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_4.r T3_3.r T4_4.r T5_6.l suffix1906 = some suffix1906 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_4.r T3_3.r T4_4.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1906
  | decide +kernel

theorem ok_root_3_4_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_4.r T3_3.r T4_4.r T5_6.r suffix1906 = some suffix1906 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_4.r T3_3.r T4_4.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1906
  | decide +kernel

theorem ok_root_3_4_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_4.l T3_3.l T4_4.l T5_6.l suffix1906 = some suffix1915 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_4.l T3_3.l T4_4.l T5_6.l ([0, 1, 1, 7620029828009822, 7778058871860830, 79352588953473022, 1, 367925043101573118, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1915
  | decide +kernel

theorem ok_root_3_4_6_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_3.l.l T4_4.l.l T5_6.r.l suffix1916 = some suffix1917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_3.l.l T4_4.l.l T5_6.r.l ([538561018499399678] ++ tail) = some tail from by
      intro tail
      rfl) suffix1917
  | decide +kernel

theorem ok_root_3_4_6_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_3.l.l T4_4.l.l T5_6.r.r suffix1917 = some suffix1950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_3.l.l T4_4.l.l T5_6.r.r ([0, 1024571606669803518, 859, 859, 859, 1, 751, 1, 859, 1317278971049549654, 1740379790080220790, 898857355838529534, 1353492125446053662, 1, 1731135413948522214, 1, 1326215844459454358, 751, 751, 859, 859, 751, 751, 859, 751, 751, 751, 859, 859, 751, 751, 1355, 751] ++ tail) = some tail from by
      intro tail
      rfl) suffix1950
  | decide +kernel

theorem ok_root_3_4_6_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_3.l.l T4_4.l.r T5_6.r.l suffix1950 = some suffix1951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_3.l.l T4_4.l.r T5_6.r.l ([7681199272001534] ++ tail) = some tail from by
      intro tail
      rfl) suffix1951
  | decide +kernel

theorem ok_root_3_4_6_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_3.l.l T4_4.l.r T5_6.r.r suffix1951 = some suffix1952 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_3.l.l T4_4.l.r T5_6.r.r ([403848072474066942] ++ tail) = some tail from by
      intro tail
      rfl) suffix1952
  | decide +kernel

theorem ok_root_3_4_6_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_3.l.r T4_4.l.l T5_6.r.l suffix1952 = some suffix1953 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_3.l.r T4_4.l.l T5_6.r.l ([736332768778797054] ++ tail) = some tail from by
      intro tail
      rfl) suffix1953
  | decide +kernel

theorem ok_root_3_4_6_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_3.l.r T4_4.l.l T5_6.r.r suffix1953 = some suffix1983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_3.l.r T4_4.l.l T5_6.r.r ([0, 1, 1523680109347815422, 1, 1, 1, 1, 1, 1, 1, 1355, 1, 1, 1, 751, 751, 1355, 751, 751, 751, 1355, 1355, 751, 751, 1355, 751, 751, 751, 1355, 1355] ++ tail) = some tail from by
      intro tail
      rfl) suffix1983
  | decide +kernel

theorem ok_root_3_4_6_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_3.l.r T4_4.l.r T5_6.r.l suffix1983 = some suffix1984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_3.l.r T4_4.l.r T5_6.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1984
  | decide +kernel

theorem ok_root_3_4_6_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_3.l.r T4_4.l.r T5_6.r.r suffix1984 = some suffix1985 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_3.l.r T4_4.l.r T5_6.r.r ([628457054533443582] ++ tail) = some tail from by
      intro tail
      rfl) suffix1985
  | decide +kernel

theorem ok_root_3_4_6_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_3.l.l T4_4.l.l T5_6.r.l suffix1985 = some suffix1986 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_3.l.l T4_4.l.l T5_6.r.l ([1042902183726555134] ++ tail) = some tail from by
      intro tail
      rfl) suffix1986
  | decide +kernel

theorem ok_root_3_4_6_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_3.l.l T4_4.l.l T5_6.r.r suffix1986 = some suffix1987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_3.l.l T4_4.l.l T5_6.r.r ([1767559382612057774] ++ tail) = some tail from by
      intro tail
      rfl) suffix1987
  | decide +kernel

theorem ok_root_3_4_6_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_3.l.l T4_4.l.r T5_6.r.l suffix1987 = some suffix1988 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_3.l.l T4_4.l.r T5_6.r.l ([539035106032451582] ++ tail) = some tail from by
      intro tail
      rfl) suffix1988
  | decide +kernel

theorem ok_root_3_4_6_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_3.l.l T4_4.l.r T5_6.r.r suffix1988 = some suffix1989 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_3.l.l T4_4.l.r T5_6.r.r ([1025265098450731006] ++ tail) = some tail from by
      intro tail
      rfl) suffix1989
  | decide +kernel

theorem ok_root_3_4_6_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_3.l.r T4_4.l.l T5_6.r.l suffix1989 = some suffix1990 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_3.l.r T4_4.l.l T5_6.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1990
  | decide +kernel

theorem ok_root_3_4_6_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_3.l.r T4_4.l.l T5_6.r.r suffix1990 = some suffix1991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_3.l.r T4_4.l.l T5_6.r.r ([1767058606244503446] ++ tail) = some tail from by
      intro tail
      rfl) suffix1991
  | decide +kernel

theorem ok_root_3_4_6_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_3.l.r T4_4.l.r T5_6.r.l suffix1991 = some suffix1992 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_3.l.r T4_4.l.r T5_6.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1992
  | decide +kernel

theorem ok_root_3_4_6_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_3.l.r T4_4.l.r T5_6.r.r suffix1992 = some suffix1993 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_3.l.r T4_4.l.r T5_6.r.r ([1123764632285470718] ++ tail) = some tail from by
      intro tail
      rfl) suffix1993
  | decide +kernel

theorem ok_root_3_4_6_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_3.l.l T4_4.l.l T5_6.r.l suffix1993 = some suffix2026 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_3.l.l T4_4.l.l T5_6.r.l ([0, 88500182694379518, 751, 7663864457088854, 859, 1, 751, 1, 859, 340657506886443006, 751, 43745172140097534, 223836260568547326, 1, 751, 1, 1355, 7611259454525246, 751, 7778161900662390, 859, 751, 751, 7576169362231014, 751, 147, 751, 7874610088562462, 7966780245962614, 147, 751, 7611130781527958, 751] ++ tail) = some tail from by
      intro tail
      rfl) suffix2026
  | decide +kernel

theorem ok_root_3_4_6_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_3.l.l T4_4.l.l T5_6.r.r suffix2026 = some suffix2059 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_3.l.l T4_4.l.l T5_6.r.r ([0, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 219, 219, 751, 219, 751, 751, 751, 751, 751, 219, 751, 751, 751, 751, 751, 751] ++ tail) = some tail from by
      intro tail
      rfl) suffix2059
  | decide +kernel

theorem ok_root_3_4_6_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_3.l.l T4_4.l.r T5_6.r.l suffix2059 = some suffix2060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_3.l.l T4_4.l.r T5_6.r.l ([7883380160499374] ++ tail) = some tail from by
      intro tail
      rfl) suffix2060
  | decide +kernel

theorem ok_root_3_4_6_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_3.l.l T4_4.l.r T5_6.r.r suffix2060 = some suffix2093 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_3.l.l T4_4.l.r T5_6.r.r ([0, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 859, 751, 859, 859, 859, 859, 859, 859, 859, 751, 859, 859] ++ tail) = some tail from by
      intro tail
      rfl) suffix2093
  | decide +kernel

theorem ok_root_3_4_6_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_3.l.r T4_4.l.l T5_6.r.l suffix2093 = some suffix2123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_3.l.r T4_4.l.l T5_6.r.l ([0, 1, 751, 1, 1355, 1, 751, 1355, 1, 751, 1355, 1355, 751, 1355, 88192911389569022, 751, 1, 751, 1, 751, 1, 1355, 1, 751, 1, 751, 1, 751, 1, 1355] ++ tail) = some tail from by
      intro tail
      rfl) suffix2123
  | decide +kernel

theorem ok_root_3_4_6_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_3.l.r T4_4.l.l T5_6.r.r suffix2123 = some suffix2156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_3.l.r T4_4.l.l T5_6.r.r ([0, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751] ++ tail) = some tail from by
      intro tail
      rfl) suffix2156
  | decide +kernel

theorem ok_root_3_4_6_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_3.l.r T4_4.l.r T5_6.r.l suffix2156 = some suffix2157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_3.l.r T4_4.l.r T5_6.r.l ([7505748977815446] ++ tail) = some tail from by
      intro tail
      rfl) suffix2157
  | decide +kernel

theorem ok_root_3_4_6_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_3.l.r T4_4.l.r T5_6.r.r suffix2157 = some suffix2190 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_3.l.r T4_4.l.r T5_6.r.r ([0, 859, 859, 859, 859, 1355, 859, 1355, 859, 859, 751, 859, 859, 1355, 859, 1355, 859, 859, 751, 859, 859, 859, 751, 859, 859, 751, 751, 859, 859, 1355, 751, 1355, 859] ++ tail) = some tail from by
      intro tail
      rfl) suffix2190
  | decide +kernel

theorem ok_root_3_4_6_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_3.l.l T4_4.l.l T5_6.r.l suffix2190 = some suffix2191 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_3.l.l T4_4.l.l T5_6.r.l ([791069679581241342] ++ tail) = some tail from by
      intro tail
      rfl) suffix2191
  | decide +kernel

theorem ok_root_3_4_6_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_3.l.l T4_4.l.l T5_6.r.r suffix2191 = some suffix2224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_3.l.l T4_4.l.l T5_6.r.r ([0, 751, 751, 818222841341181950, 751, 751, 751, 751, 751, 1749843639229488670, 751, 1318007801871605462, 1876242873557458310, 751, 751, 1355, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 1115886035717332718, 751, 751, 751, 751, 751] ++ tail) = some tail from by
      intro tail
      rfl) suffix2224
  | decide +kernel

theorem ok_root_3_4_6_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_3.l.l T4_4.l.r T5_6.r.l suffix2224 = some suffix2225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_3.l.l T4_4.l.r T5_6.r.l ([215219697322180606] ++ tail) = some tail from by
      intro tail
      rfl) suffix2225
  | decide +kernel

theorem ok_root_3_4_6_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_3.l.l T4_4.l.r T5_6.r.r suffix2225 = some suffix2252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_3.l.l T4_4.l.r T5_6.r.r ([0, 377410603788353534, 859, 859, 1355, 859, 1355, 859, 13, 1355, 1355, 1355, 859, 859, 859, 859, 859, 751, 859, 859, 13, 13, 13, 1355, 1355, 1355, 859] ++ tail) = some tail from by
      intro tail
      rfl) suffix2252
  | decide +kernel

theorem ok_root_3_4_6_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_3.l.r T4_4.l.l T5_6.r.l suffix2252 = some suffix2253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_3.l.r T4_4.l.l T5_6.r.l ([997620282707984382] ++ tail) = some tail from by
      intro tail
      rfl) suffix2253
  | decide +kernel

theorem ok_root_3_4_6_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_3.l.r T4_4.l.l T5_6.r.r suffix2253 = some suffix2286 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_3.l.r T4_4.l.l T5_6.r.r ([0, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 1355, 751, 751, 751, 1355, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751] ++ tail) = some tail from by
      intro tail
      rfl) suffix2286
  | decide +kernel

theorem ok_root_3_4_6_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_3.l.r T4_4.l.r T5_6.r.l suffix2286 = some suffix2287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_3.l.r T4_4.l.r T5_6.r.l ([421766039832862718] ++ tail) = some tail from by
      intro tail
      rfl) suffix2287
  | decide +kernel

theorem ok_root_3_4_6_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_3.l.r T4_4.l.r T5_6.r.r suffix2287 = some suffix2320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_3.l.r T4_4.l.r T5_6.r.r ([0, 1355, 859, 1355, 859, 1355, 1355, 1355, 1355, 1355, 1355, 1355, 1355, 1355, 1355, 1355, 1355, 1355, 751, 1355, 859, 1355, 751, 1355, 859, 1355, 751, 1355, 1355, 1355, 751, 1355, 1355] ++ tail) = some tail from by
      intro tail
      rfl) suffix2320
  | decide +kernel

theorem ok_root_3_4_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.l.v).add T4_4.l.v).add T5_6.r.v) T1_6.r T2_4.l T3_3.l T4_4.l T5_6.r suffix1915 = some suffix2320 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_4.l T3_3.l T4_4.l T5_6.r suffix1916 = some suffix2320
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1993)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1985)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1952)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1950)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1917)
            · exact ok_root_3_4_6_b17_b0
            · exact ok_root_3_4_6_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1951)
            · exact ok_root_3_4_6_b17_b2
            · exact ok_root_3_4_6_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1983)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1953)
            · exact ok_root_3_4_6_b17_b4
            · exact ok_root_3_4_6_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1984)
            · exact ok_root_3_4_6_b17_b6
            · exact ok_root_3_4_6_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1989)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1987)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1986)
            · exact ok_root_3_4_6_b17_b8
            · exact ok_root_3_4_6_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1988)
            · exact ok_root_3_4_6_b17_b10
            · exact ok_root_3_4_6_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1991)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1990)
            · exact ok_root_3_4_6_b17_b12
            · exact ok_root_3_4_6_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1992)
            · exact ok_root_3_4_6_b17_b14
            · exact ok_root_3_4_6_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2190)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2093)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2059)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2026)
            · exact ok_root_3_4_6_b17_b16
            · exact ok_root_3_4_6_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2060)
            · exact ok_root_3_4_6_b17_b18
            · exact ok_root_3_4_6_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2156)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2123)
            · exact ok_root_3_4_6_b17_b20
            · exact ok_root_3_4_6_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2157)
            · exact ok_root_3_4_6_b17_b22
            · exact ok_root_3_4_6_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2252)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2224)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2191)
            · exact ok_root_3_4_6_b17_b24
            · exact ok_root_3_4_6_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2225)
            · exact ok_root_3_4_6_b17_b26
            · exact ok_root_3_4_6_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2286)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2253)
            · exact ok_root_3_4_6_b17_b28
            · exact ok_root_3_4_6_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2287)
            · exact ok_root_3_4_6_b17_b30
            · exact ok_root_3_4_6_b17_b31

theorem ok_root_3_4_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_4.l T3_3.l T4_4.r T5_6.l suffix2320 = some suffix2321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_4.l T3_3.l T4_4.r T5_6.l ([7821360757575566] ++ tail) = some tail from by
      intro tail
      rfl) suffix2321
  | decide +kernel

theorem ok_root_3_4_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_4.l T3_3.l T4_4.r T5_6.r suffix2321 = some suffix2334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_4.l T3_3.l T4_4.r T5_6.r ([0, 8133193309236998, 7663435002548174, 529966179281666046, 8045772907900334, 8458412134354262, 7751653144800846, 7883268114386558, 8107182090702166, 557958178056809926, 7883062500544446, 206133229799223294, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2334
  | decide +kernel

theorem ok_root_3_4_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_4.l T3_3.r T4_4.l T5_6.l suffix2334 = some suffix2335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_4.l T3_3.r T4_4.l T5_6.l ([925668446888587262] ++ tail) = some tail from by
      intro tail
      rfl) suffix2335
  | decide +kernel

theorem ok_root_3_4_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.r.v).add T4_4.l.v).add T5_6.r.v) T1_6.r T2_4.l T3_3.r T4_4.l T5_6.r suffix2335 = some suffix2438 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.r.v).add T4_4.l.v).add T5_6.r.v) T1_6.r T2_4.l T3_3.r T4_4.l T5_6.r ([0, 1, 1532458777092726782, 1, 853188915724611582, 1, 1, 1865680864688635902, 1, 1, 763108500176195582, 1424355050801844222, 178247174052245502, 0, 1355, 1355, 1355, 1355, 1355, 1, 1355, 1355, 1355, 1355, 1355, 1355, 1355, 1355, 1355, 859, 1355, 1355, 1, 1355, 1355, 751, 1355, 1355, 1355, 1355, 1355, 1355, 1721166290168049662, 969948798818013182, 1217804563848617982, 0, 751, 751, 1355, 751, 1355, 1355, 1355, 751, 1355, 1355, 1, 1355, 751, 751, 751, 751, 1355, 751, 1355, 751, 751, 751, 1355, 751, 1, 751, 1355, 1355, 1, 0, 1355, 1355, 1355, 1355, 1355, 1355, 1355, 1355, 1355, 751, 1355, 1355, 1355, 1355, 1355, 1355, 1355, 1355, 1355, 1355, 1355, 1355, 1355, 1, 2108317168512630782, 1, 1370601658468470782] ++ tail) = some tail from by
      intro tail
      rfl) suffix2438
  | decide +kernel

theorem ok_root_3_4_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_4.l T3_3.r T4_4.r T5_6.l suffix2438 = some suffix2439 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_4.l T3_3.r T4_4.r T5_6.l ([259627802236415998] ++ tail) = some tail from by
      intro tail
      rfl) suffix2439
  | decide +kernel

theorem ok_root_3_4_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_4.l T3_3.r T4_4.r T5_6.r suffix2439 = some suffix2451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_4.l T3_3.r T4_4.r T5_6.r ([0, 1, 1, 1, 7426617985003430, 7769176259505686, 277150546490716158, 1, 466643748954501118, 7830234042576798, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2451
  | decide +kernel

theorem ok_root_3_4_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_4.r T3_3.l T4_4.l T5_6.l suffix2451 = some suffix2452 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_4.r T3_3.l T4_4.l T5_6.l ([1741354846097014782] ++ tail) = some tail from by
      intro tail
      rfl) suffix2452
  | decide +kernel

theorem ok_root_3_4_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.l.v).add T4_4.l.v).add T5_6.r.v) T1_6.r T2_4.r T3_3.l T4_4.l T5_6.r suffix2452 = some suffix2465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.l.v).add T4_4.l.v).add T5_6.r.v) T1_6.r T2_4.r T3_3.l T4_4.l T5_6.r ([0, 2190932597104713134, 2172496535604960846, 1605605400059584446, 1597125408279502598, 2434381286685547862, 1849756798044061126, 1587538499660160974, 2343624199060332158, 1007171818089832446, 1596852712065130494, 2686055714081742166, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2465
  | decide +kernel

theorem ok_root_3_4_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_4.r T3_3.l T4_4.r T5_6.l suffix2465 = some suffix2465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_4.r T3_3.l T4_4.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2465
  | decide +kernel

theorem ok_root_3_4_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_4.r T3_3.l T4_4.r T5_6.r suffix2465 = some suffix2466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_4.r T3_3.l T4_4.r T5_6.r ([2074505769744387422] ++ tail) = some tail from by
      intro tail
      rfl) suffix2466
  | decide +kernel

theorem ok_root_3_4_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_4.r T3_3.r T4_4.l T5_6.l suffix2466 = some suffix2467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_4.r T3_3.r T4_4.l T5_6.l ([1848773691258142718] ++ tail) = some tail from by
      intro tail
      rfl) suffix2467
  | decide +kernel

theorem ok_root_3_4_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.r.v).add T4_4.l.v).add T5_6.r.v) T1_6.r T2_4.r T3_3.r T4_4.l T5_6.r suffix2467 = some suffix2479 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.r.v).add T4_4.l.v).add T5_6.r.v) T1_6.r T2_4.r T3_3.r T4_4.l T5_6.r ([0, 1, 1, 1, 2370000030875525030, 1, 1650237230742405118, 2477559188457512958, 1, 2676530189260824086, 2136651872499408798, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2479
  | decide +kernel

theorem ok_root_3_4_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_4.r T3_3.r T4_4.r T5_6.l suffix2479 = some suffix2479 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_4.r T3_3.r T4_4.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2479
  | decide +kernel

theorem ok_root_3_4_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_4.r T3_3.r T4_4.r T5_6.r suffix2479 = some suffix2482 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_4.r T3_3.r T4_4.r T5_6.r ([0, 1024975204487413758, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2482
  | decide +kernel

theorem ok_root_3_4_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_4.v).add T3_3.v).add T4_4.v).add T5_6.v) T1_6 T2_4 T3_3 T4_4 T5_6 suffix1890 = some suffix2482 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_4 T3_3 T4_4 T5_6 suffix1891 = some suffix2482
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1906)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1904)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1902)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1901)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1892)
            · exact ok_root_3_4_6_b0
            · exact ok_root_3_4_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1901)
            · exact ok_root_3_4_6_b2
            · exact ok_root_3_4_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1903)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1902)
            · exact ok_root_3_4_6_b4
            · exact ok_root_3_4_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1903)
            · exact ok_root_3_4_6_b6
            · exact ok_root_3_4_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1905)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1905)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1904)
            · exact ok_root_3_4_6_b8
            · exact ok_root_3_4_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1905)
            · exact ok_root_3_4_6_b10
            · exact ok_root_3_4_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1906)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1905)
            · exact ok_root_3_4_6_b12
            · exact ok_root_3_4_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1906)
            · exact ok_root_3_4_6_b14
            · exact ok_root_3_4_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2451)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2334)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2320)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1915)
            · exact ok_root_3_4_6_b16
            · exact ok_root_3_4_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2321)
            · exact ok_root_3_4_6_b18
            · exact ok_root_3_4_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2438)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2335)
            · exact ok_root_3_4_6_b20
            · exact ok_root_3_4_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2439)
            · exact ok_root_3_4_6_b22
            · exact ok_root_3_4_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2466)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2465)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2452)
            · exact ok_root_3_4_6_b24
            · exact ok_root_3_4_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2465)
            · exact ok_root_3_4_6_b26
            · exact ok_root_3_4_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2479)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2467)
            · exact ok_root_3_4_6_b28
            · exact ok_root_3_4_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2479)
            · exact ok_root_3_4_6_b30
            · exact ok_root_3_4_6_b31

theorem ok_root_3_4_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_4.l.v).add T5_7.l.v) T1_6.l T2_4.l T3_3.l T4_4.l T5_7.l suffix2483 = some suffix2496 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_4.l.v).add T5_7.l.v) T1_6.l T2_4.l T3_3.l T4_4.l T5_7.l ([0, 2154209681659141670, 3054177447063854246, 1407402950388621270, 2766636220585876870, 2189724422313615150, 17, 1324723657177640958, 1805949067917094334, 2379538930400763270, 2388124363627961918, 1875258840014921606, 2730243299771162222] ++ tail) = some tail from by
      intro tail
      rfl) suffix2496
  | decide +kernel

theorem ok_root_3_4_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_4.l.v).add T5_7.r.v) T1_6.l T2_4.l T3_3.l T4_4.l T5_7.r suffix2496 = some suffix2499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_4.l.v).add T5_7.r.v) T1_6.l T2_4.l T3_3.l T4_4.l T5_7.r ([0, 4112521766777219026, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2499
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_04
