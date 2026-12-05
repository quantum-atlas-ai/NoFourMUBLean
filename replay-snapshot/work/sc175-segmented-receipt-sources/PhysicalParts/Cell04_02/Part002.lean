import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_02.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_9_1 : run_root_2_9 T5_1 suffix1796 = some suffix1827 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_1 ([0, 7532205541305478, 7958034812898870, 602380846059319294, 0, 7233923715591694, 7603154767498366, 7480181280844682, 8002779966630642, 7822751463083326, 21, 7664726781832178, 0, 7269366459723598, 7049678907936334, 699900505330413566, 340614473282678782, 1326234245439377350, 43166375541313478, 1298913898340110150, 125771765064810494, 0, 125254363188678254, 8284134072666554, 44049390753524918, 1246215074821208858, 0, 1308790815587945990, 1272568873889762598, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1827
  | decide +kernel

theorem ok_root_2_9_2 : run_root_2_9 T5_2 suffix1827 = some suffix1827 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1827
  | decide +kernel

theorem ok_root_2_9_3 : run_root_2_9 T5_3 suffix1827 = some suffix1827 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1827
  | decide +kernel

theorem ok_root_2_9_4 : run_root_2_9 T5_4 suffix1827 = some suffix1827 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1827
  | decide +kernel

theorem ok_root_2_9_5 : run_root_2_9 T5_5 suffix1827 = some suffix1827 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1827
  | decide +kernel

theorem ok_root_2_9_6 : run_root_2_9 T5_6 suffix1827 = some suffix1827 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1827
  | decide +kernel

theorem ok_root_2_9_7 : run_root_2_9 T5_7 suffix1827 = some suffix1827 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1827
  | decide +kernel

theorem ok_root_2_9_8 : run_root_2_9 T5_8 suffix1827 = some suffix1827 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1827
  | decide +kernel

theorem ok_root_2_9_9 : run_root_2_9 T5_9 suffix1827 = some suffix1827 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1827
  | decide +kernel

theorem ok_root_2_9_10 : run_root_2_9 T5_10 suffix1827 = some suffix1827 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1827
  | decide +kernel

theorem ok_root_2_9_11 : run_root_2_9 T5_11 suffix1827 = some suffix1842 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_11 ([0, 2587098090278972430, 0, 13, 13, 13, 13, 13, 3118179798798035946, 0, 3653562796159966018, 3235801154741684250, 3528016160831203682, 3860825136453302426, 3742715597758024806] ++ tail) = some tail from by
      intro tail
      rfl) suffix1842
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix126 = some suffix1842 := by
  have h12 : allH [] run_root_2_9 suffix1842 = some suffix1842 := rfl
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

theorem ok_root_2_10 : run_root_2 T4_10 suffix1842 = some suffix1850 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_10 ([0, 2857307378278133638, 3598382528826223926, 2964264442044649022, 2938354819903785762, 0, 2082803867185032430, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1850
  | decide +kernel

theorem ok_root_2_11 : run_root_2 T4_11 suffix1850 = some suffix1850 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1850
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix48 = some suffix1850 := by
  have h12 : allH [] run_root_2 suffix1850 = some suffix1850 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_2.v).add T3_3.v).add v.v) T1_4 T2_2 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix1850 = some suffix1850 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1850
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix1850 = some suffix1850 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1850
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix1850 = some suffix1855 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([0, 17, 0, 2170741774759627878, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1855
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix1855 = some suffix1872 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([0, 17, 17, 17, 0, 1927546879871577374, 0, 17, 17, 17, 17, 17, 0, 2170741217298328894, 2499502409458088642, 2486123341843942958, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1872
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix1872 = some suffix1873 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1873
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix1873 = some suffix1873 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1873
  | decide +kernel

theorem ok_root_3_6 : run_root_3 T4_6 suffix1873 = some suffix1874 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_6 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1874
  | decide +kernel

theorem ok_root_3_7 : run_root_3 T4_7 suffix1874 = some suffix1876 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_7 ([8274497567139554, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1876
  | decide +kernel

theorem ok_root_3_8 : run_root_3 T4_8 suffix1876 = some suffix1883 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_8 ([0, 0, 0, 315248832537080398, 117037997794260058, 0, 8389816399107538] ++ tail) = some tail from by
      intro tail
      rfl) suffix1883
  | decide +kernel

noncomputable def run_root_3_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_2.v).add T3_3.v).add T4_9.v).add v.v) T1_4 T2_2 T3_3 T4_9 v

theorem ok_root_3_9_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.l.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_2.l T3_3.l T4_9.l T5_0.l suffix1884 = some suffix1884 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.l.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_2.l T3_3.l T4_9.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1884
  | decide +kernel

theorem ok_root_3_9_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.l.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_2.l T3_3.l T4_9.l T5_0.r suffix1884 = some suffix1885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.l.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_2.l T3_3.l T4_9.l T5_0.r ([6732095853829122] ++ tail) = some tail from by
      intro tail
      rfl) suffix1885
  | decide +kernel

theorem ok_root_3_9_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.l.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_2.l T3_3.l T4_9.r T5_0.l suffix1885 = some suffix1885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.l.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_2.l T3_3.l T4_9.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1885
  | decide +kernel

theorem ok_root_3_9_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.l.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_2.l T3_3.l T4_9.r T5_0.r suffix1885 = some suffix1885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.l.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_2.l T3_3.l T4_9.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1885
  | decide +kernel

theorem ok_root_3_9_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.r.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_2.l T3_3.r T4_9.l T5_0.l suffix1885 = some suffix1885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.r.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_2.l T3_3.r T4_9.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1885
  | decide +kernel

theorem ok_root_3_9_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.r.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_2.l T3_3.r T4_9.l T5_0.r suffix1885 = some suffix1885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.r.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_2.l T3_3.r T4_9.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1885
  | decide +kernel

theorem ok_root_3_9_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.r.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_2.l T3_3.r T4_9.r T5_0.l suffix1885 = some suffix1885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.r.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_2.l T3_3.r T4_9.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1885
  | decide +kernel

theorem ok_root_3_9_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.r.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_2.l T3_3.r T4_9.r T5_0.r suffix1885 = some suffix1885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.r.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_2.l T3_3.r T4_9.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1885
  | decide +kernel

theorem ok_root_3_9_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.l.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_2.r T3_3.l T4_9.l T5_0.l suffix1885 = some suffix1885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.l.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_2.r T3_3.l T4_9.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1885
  | decide +kernel

theorem ok_root_3_9_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.l.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_2.r T3_3.l T4_9.l T5_0.r suffix1885 = some suffix1885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.l.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_2.r T3_3.l T4_9.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1885
  | decide +kernel

theorem ok_root_3_9_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.l.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_2.r T3_3.l T4_9.r T5_0.l suffix1885 = some suffix1885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.l.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_2.r T3_3.l T4_9.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1885
  | decide +kernel

theorem ok_root_3_9_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.l.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_2.r T3_3.l T4_9.r T5_0.r suffix1885 = some suffix1885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.l.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_2.r T3_3.l T4_9.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1885
  | decide +kernel

theorem ok_root_3_9_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.r.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_2.r T3_3.r T4_9.l T5_0.l suffix1885 = some suffix1885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.r.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_2.r T3_3.r T4_9.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1885
  | decide +kernel

theorem ok_root_3_9_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.r.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_2.r T3_3.r T4_9.l T5_0.r suffix1885 = some suffix1885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.r.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_2.r T3_3.r T4_9.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1885
  | decide +kernel

theorem ok_root_3_9_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.r.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_2.r T3_3.r T4_9.r T5_0.l suffix1885 = some suffix1885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.r.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_2.r T3_3.r T4_9.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1885
  | decide +kernel

theorem ok_root_3_9_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.r.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_2.r T3_3.r T4_9.r T5_0.r suffix1885 = some suffix1885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.r.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_2.r T3_3.r T4_9.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1885
  | decide +kernel

theorem ok_root_3_9_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.l.v).add T4_9.l.v).add T5_0.l.v) T1_4.r T2_2.l T3_3.l T4_9.l T5_0.l suffix1885 = some suffix1923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.l.v).add T4_9.l.v).add T5_0.l.v) T1_4.r T2_2.l T3_3.l T4_9.l T5_0.l ([0, 2089738354533858870, 0, 387, 387, 123, 123, 3959178848033044306, 0, 387, 387, 387, 387, 123, 387, 387, 387, 123, 387, 123, 123, 387, 123, 123, 123, 387, 123, 123, 123, 0, 2660070486448272366, 0, 387, 123, 387, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix1923
  | decide +kernel

theorem ok_root_3_9_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.l.v).add T4_9.l.v).add T5_0.r.v) T1_4.r T2_2.l T3_3.l T4_9.l T5_0.r suffix1923 = some suffix2069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.l.v).add T4_9.l.v).add T5_0.r.v) T1_4.r T2_2.l T3_3.l T4_9.l T5_0.r ([0, 7075023863876250, 5549703562731518, 6671214808837406, 529632346664598162, 21, 1532677582304976238, 285894107223752158, 0, 387, 123, 387, 123, 123, 123, 123, 123, 123, 123, 21, 0, 123, 387, 387, 387, 387, 387, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 0, 21, 21, 240331248123989886, 21, 285358448388665006, 123, 123, 21, 123, 123, 21, 123, 123, 123, 123, 123, 0, 123, 123, 123, 123, 7111140427753706, 0, 387, 7646279718533562, 2128347581191813098, 21, 123, 123, 123, 123, 123, 123, 8126002562418458, 0, 123, 123, 123, 123, 123, 123, 2550665972239301546, 387, 387, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 0, 6680242502749734, 21, 807529198500794366, 186490362525413254, 21, 123, 21, 808100192693935702, 6803464904715878, 1658629482534063878, 663669200025604094, 744997266165824902, 1631537670644551310, 555512646324326350, 123, 123, 123, 123, 123, 123, 123, 123, 123, 1019, 123, 123, 123, 123, 123, 123, 8038514053539170, 0, 123, 123, 7313449607763962] ++ tail) = some tail from by
      intro tail
      rfl) suffix2069
  | decide +kernel

theorem ok_root_3_9_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.l.v).add T4_9.r.v).add T5_0.l.v) T1_4.r T2_2.l T3_3.l T4_9.r T5_0.l suffix2069 = some suffix2108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.l.v).add T4_9.r.v).add T5_0.l.v) T1_4.r T2_2.l T3_3.l T4_9.r T5_0.l ([0, 2756209896267570606, 3751504289536891546, 0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 123, 387, 387, 387, 123, 387, 3143519464611040430, 1621615104489420630, 0, 387, 387, 387, 123, 387, 387, 123, 387, 387, 387, 3742497450023550118, 3715581388313852258] ++ tail) = some tail from by
      intro tail
      rfl) suffix2108
  | decide +kernel

theorem ok_root_3_9_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.l.v).add T4_9.r.v).add T5_0.r.v) T1_4.r T2_2.l T3_3.l T4_9.r T5_0.r suffix2108 = some suffix2264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.l.v).add T4_9.r.v).add T5_0.r.v) T1_4.r T2_2.l T3_3.l T4_9.r T5_0.r ([0, 1639529329353281534, 564106437998399486, 2378646501639716366, 1469592986696183318, 0, 387, 387, 387, 1720981340202946558, 387, 1095130963733540862, 17, 1693836691583823870, 387, 387, 387, 387, 387, 387, 387, 2162061098015461374, 123, 123, 387, 387, 123, 123, 387, 387, 123, 123, 387, 123, 123, 123, 123, 123, 0, 600328947436564390, 21, 1171912016833146878, 609309758454279974, 1023464666835054590, 510459264835800998, 1577112476906942462, 1059528751338672126, 933282886283366398, 519440075861897006, 1549976632979156990, 387, 249813437269421406, 861370600106799038, 609635214176669358, 123, 21, 888343819380494150, 618589636881772118, 123, 339718303638629926, 387, 762511310428966846, 123, 123, 123, 780472932413976390, 2458973175424708286, 1405747439249412094, 0, 387, 123, 17, 1351484444809998334, 123, 123, 387, 123, 5268668220365230, 2413937368331013366, 1441574089455341174, 0, 387, 387, 387, 387, 387, 123, 387, 2657351001105633238, 387, 387, 387, 3044915011512311534, 2972954097188445758, 3062832738897927878, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 387, 123, 123, 123, 123, 123, 0, 1550222596923314174, 897592609862496254, 2000327301130506238, 1442224433193316350, 1496056410644353022, 807424014860398590, 1982198656449064958, 1406098982196826110, 2126647541883531094, 1370338199484076030, 2423665189194559350, 1829436891635003390, 2117561289460789006, 1325214371095678950, 2423577305573789518, 1820341817341046750, 123, 123, 123, 1181161005206286334, 123, 123, 123, 123, 123, 123, 123, 1019, 123, 123, 123, 123, 3098597910824328806, 2108642373258628694, 0, 123, 123, 123, 123, 123, 123, 1059774921073408994, 2999404790954556614, 2081304494102916470] ++ tail) = some tail from by
      intro tail
      rfl) suffix2264
  | decide +kernel

theorem ok_root_3_9_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.r.v).add T4_9.l.v).add T5_0.l.v) T1_4.r T2_2.l T3_3.r T4_9.l T5_0.l suffix2264 = some suffix2264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.r.v).add T4_9.l.v).add T5_0.l.v) T1_4.r T2_2.l T3_3.r T4_9.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2264
  | decide +kernel

theorem ok_root_3_9_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.r.v).add T4_9.l.v).add T5_0.r.v) T1_4.r T2_2.l T3_3.r T4_9.l T5_0.r suffix2264 = some suffix2265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.r.v).add T4_9.l.v).add T5_0.r.v) T1_4.r T2_2.l T3_3.r T4_9.l T5_0.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2265
  | decide +kernel

theorem ok_root_3_9_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.r.v).add T4_9.r.v).add T5_0.l.v) T1_4.r T2_2.l T3_3.r T4_9.r T5_0.l suffix2265 = some suffix2265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.r.v).add T4_9.r.v).add T5_0.l.v) T1_4.r T2_2.l T3_3.r T4_9.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2265
  | decide +kernel

theorem ok_root_3_9_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.r.v).add T4_9.r.v).add T5_0.r.v) T1_4.r T2_2.l T3_3.r T4_9.r T5_0.r suffix2265 = some suffix2267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.r.v).add T4_9.r.v).add T5_0.r.v) T1_4.r T2_2.l T3_3.r T4_9.r T5_0.r ([0, 1023728884231985594] ++ tail) = some tail from by
      intro tail
      rfl) suffix2267
  | decide +kernel

theorem ok_root_3_9_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.l.v).add T4_9.l.v).add T5_0.l.v) T1_4.r T2_2.r T3_3.l T4_9.l T5_0.l suffix2267 = some suffix2268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.l.v).add T4_9.l.v).add T5_0.l.v) T1_4.r T2_2.r T3_3.l T4_9.l T5_0.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2268
  | decide +kernel

theorem ok_root_3_9_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.l.v).add T4_9.l.v).add T5_0.r.v) T1_4.r T2_2.r T3_3.l T4_9.l T5_0.r suffix2268 = some suffix2281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.l.v).add T4_9.l.v).add T5_0.r.v) T1_4.r T2_2.r T3_3.l T4_9.l T5_0.r ([0, 1407359911305026582, 2120074452493399258, 314932833015559586, 0, 123, 123, 123, 5, 1151472348289800530, 1124284380756309706, 1606990292676769186, 2146652803857119322] ++ tail) = some tail from by
      intro tail
      rfl) suffix2281
  | decide +kernel

theorem ok_root_3_9_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.l.v).add T4_9.r.v).add T5_0.l.v) T1_4.r T2_2.r T3_3.l T4_9.r T5_0.l suffix2281 = some suffix2282 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.l.v).add T4_9.r.v).add T5_0.l.v) T1_4.r T2_2.r T3_3.l T4_9.r T5_0.l ([3671204201351871114] ++ tail) = some tail from by
      intro tail
      rfl) suffix2282
  | decide +kernel

theorem ok_root_3_9_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.l.v).add T4_9.r.v).add T5_0.r.v) T1_4.r T2_2.r T3_3.l T4_9.r T5_0.r suffix2282 = some suffix2314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.l.v).add T4_9.r.v).add T5_0.r.v) T1_4.r T2_2.r T3_3.l T4_9.r T5_0.r ([0, 3207980325552519946, 0, 2586102097870167630, 1892790369367281406, 2748038264898178710, 9, 2604037426031771142, 1883712895857684158, 123, 1019, 1019, 1019, 123, 123, 123, 123, 1019, 1019, 3252581396148313430, 1019, 3351840607210118106, 1019, 3297529508801256718, 2613211802593410486, 3405536777970670742, 2586440996559535246, 3162716300925466970, 2064401989612534322, 2586199447598906330, 2596212717173365370, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2314
  | decide +kernel

theorem ok_root_3_9_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.r.v).add T4_9.l.v).add T5_0.l.v) T1_4.r T2_2.r T3_3.r T4_9.l T5_0.l suffix2314 = some suffix2314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.r.v).add T4_9.l.v).add T5_0.l.v) T1_4.r T2_2.r T3_3.r T4_9.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2314
  | decide +kernel

theorem ok_root_3_9_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.r.v).add T4_9.l.v).add T5_0.r.v) T1_4.r T2_2.r T3_3.r T4_9.l T5_0.r suffix2314 = some suffix2314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.r.v).add T4_9.l.v).add T5_0.r.v) T1_4.r T2_2.r T3_3.r T4_9.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2314
  | decide +kernel

theorem ok_root_3_9_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.r.v).add T4_9.r.v).add T5_0.l.v) T1_4.r T2_2.r T3_3.r T4_9.r T5_0.l suffix2314 = some suffix2314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.r.v).add T4_9.r.v).add T5_0.l.v) T1_4.r T2_2.r T3_3.r T4_9.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2314
  | decide +kernel

theorem ok_root_3_9_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.r.v).add T4_9.r.v).add T5_0.r.v) T1_4.r T2_2.r T3_3.r T4_9.r T5_0.r suffix2314 = some suffix2315 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_3.r.v).add T4_9.r.v).add T5_0.r.v) T1_4.r T2_2.r T3_3.r T4_9.r T5_0.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2315
  | decide +kernel

theorem ok_root_3_9_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_2.v).add T3_3.v).add T4_9.v).add T5_0.v) T1_4 T2_2 T3_3 T4_9 T5_0 suffix1883 = some suffix2315 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_2 T3_3 T4_9 T5_0 suffix1884 = some suffix2315
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1884)
            · exact ok_root_3_9_0_b0
            · exact ok_root_3_9_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
            · exact ok_root_3_9_0_b2
            · exact ok_root_3_9_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
            · exact ok_root_3_9_0_b4
            · exact ok_root_3_9_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
            · exact ok_root_3_9_0_b6
            · exact ok_root_3_9_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
            · exact ok_root_3_9_0_b8
            · exact ok_root_3_9_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
            · exact ok_root_3_9_0_b10
            · exact ok_root_3_9_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
            · exact ok_root_3_9_0_b12
            · exact ok_root_3_9_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
            · exact ok_root_3_9_0_b14
            · exact ok_root_3_9_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2267)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2264)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2069)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1923)
            · exact ok_root_3_9_0_b16
            · exact ok_root_3_9_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2108)
            · exact ok_root_3_9_0_b18
            · exact ok_root_3_9_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2265)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2264)
            · exact ok_root_3_9_0_b20
            · exact ok_root_3_9_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2265)
            · exact ok_root_3_9_0_b22
            · exact ok_root_3_9_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2314)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2281)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2268)
            · exact ok_root_3_9_0_b24
            · exact ok_root_3_9_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2282)
            · exact ok_root_3_9_0_b26
            · exact ok_root_3_9_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2314)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2314)
            · exact ok_root_3_9_0_b28
            · exact ok_root_3_9_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2314)
            · exact ok_root_3_9_0_b30
            · exact ok_root_3_9_0_b31

theorem ok_root_3_9_1 : run_root_3_9 T5_1 suffix2315 = some suffix2346 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_1 ([0, 0, 21, 21, 7533068879678106, 7445348501358914, 0, 6847557764033854, 690594453669949238, 6706957740076054, 6865286219525726, 1280609520818859670, 240867809295887422, 1253333111235104206, 519985433320380610, 0, 8196611237595146, 7858402918267586, 7726934044965050, 1237102786306750850, 0, 1245362927539383326, 529625418142502110, 1947361407786437822, 1191170554911992578, 1929144961130564638, 9, 1893793038072920562, 1218939623014337026, 62364295349621510, 1695749901326030634] ++ tail) = some tail from by
      intro tail
      rfl) suffix2346
  | decide +kernel

theorem ok_root_3_9_2 : run_root_3_9 T5_2 suffix2346 = some suffix2346 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2346
  | decide +kernel

theorem ok_root_3_9_3 : run_root_3_9 T5_3 suffix2346 = some suffix2346 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2346
  | decide +kernel

theorem ok_root_3_9_4 : run_root_3_9 T5_4 suffix2346 = some suffix2346 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2346
  | decide +kernel

theorem ok_root_3_9_5 : run_root_3_9 T5_5 suffix2346 = some suffix2346 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2346
  | decide +kernel

theorem ok_root_3_9_6 : run_root_3_9 T5_6 suffix2346 = some suffix2346 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2346
  | decide +kernel

theorem ok_root_3_9_7 : run_root_3_9 T5_7 suffix2346 = some suffix2346 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2346
  | decide +kernel

theorem ok_root_3_9_8 : run_root_3_9 T5_8 suffix2346 = some suffix2346 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2346
  | decide +kernel

theorem ok_root_3_9_9 : run_root_3_9 T5_9 suffix2346 = some suffix2346 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2346
  | decide +kernel

theorem ok_root_3_9_10 : run_root_3_9 T5_10 suffix2346 = some suffix2346 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2346
  | decide +kernel

theorem ok_root_3_9_11 : run_root_3_9 T5_11 suffix2346 = some suffix2347 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_11 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2347
  | decide +kernel

theorem ok_root_3_9 : run_root_3 T4_9 suffix1883 = some suffix2347 := by
  have h12 : allH [] run_root_3_9 suffix2347 = some suffix2347 := rfl
  have h11 := prepend (f := run_root_3_9) ok_root_3_9_11 h12
  have h10 := prepend (f := run_root_3_9) ok_root_3_9_10 h11
  have h9 := prepend (f := run_root_3_9) ok_root_3_9_9 h10
  have h8 := prepend (f := run_root_3_9) ok_root_3_9_8 h9
  have h7 := prepend (f := run_root_3_9) ok_root_3_9_7 h8
  have h6 := prepend (f := run_root_3_9) ok_root_3_9_6 h7
  have h5 := prepend (f := run_root_3_9) ok_root_3_9_5 h6
  have h4 := prepend (f := run_root_3_9) ok_root_3_9_4 h5
  have h3 := prepend (f := run_root_3_9) ok_root_3_9_3 h4
  have h2 := prepend (f := run_root_3_9) ok_root_3_9_2 h3
  have h1 := prepend (f := run_root_3_9) ok_root_3_9_1 h2
  have h0 := prepend (f := run_root_3_9) ok_root_3_9_0 h1
  exact h0

theorem ok_root_3_10 : run_root_3 T4_10 suffix2347 = some suffix2356 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_10 ([0, 3170541303421741666, 2945362321535003594, 2774225613612591482, 3027715059060967986, 0, 2082083137313467338, 2497038134146615762, 2487635570267547890] ++ tail) = some tail from by
      intro tail
      rfl) suffix2356
  | decide +kernel

theorem ok_root_3_11 : run_root_3 T4_11 suffix2356 = some suffix2356 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2356
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix1850 = some suffix2356 := by
  have h12 : allH [] run_root_3 suffix2356 = some suffix2356 := rfl
  have h11 := prepend (f := run_root_3) ok_root_3_11 h12
  have h10 := prepend (f := run_root_3) ok_root_3_10 h11
  have h9 := prepend (f := run_root_3) ok_root_3_9 h10
  have h8 := prepend (f := run_root_3) ok_root_3_8 h9
  have h7 := prepend (f := run_root_3) ok_root_3_7 h8
  have h6 := prepend (f := run_root_3) ok_root_3_6 h7
  have h5 := prepend (f := run_root_3) ok_root_3_5 h6
  have h4 := prepend (f := run_root_3) ok_root_3_4 h5
  have h3 := prepend (f := run_root_3) ok_root_3_3 h4
  have h2 := prepend (f := run_root_3) ok_root_3_2 h3
  have h1 := prepend (f := run_root_3) ok_root_3_1 h2
  have h0 := prepend (f := run_root_3) ok_root_3_0 h1
  exact h0

noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_2.v).add T3_4.v).add v.v) T1_4 T2_2 T3_4 v L5

theorem ok_root_4_0 : run_root_4 T4_0 suffix2356 = some suffix2356 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2356
  | decide +kernel

theorem ok_root_4_1 : run_root_4 T4_1 suffix2356 = some suffix2356 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2356
  | decide +kernel

theorem ok_root_4_2 : run_root_4 T4_2 suffix2356 = some suffix2384 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_2 ([0, 1882511939027758118, 1874749818803059186, 2278828732374895290, 0, 0, 1396122654934285750, 1775303884441386830, 0, 2181183275672431154, 9, 0, 17, 2440957709778767014, 2467980002447461154, 3143519885475507406, 17, 4305449254121679330, 0, 3861012149834902798, 4608025904068254386, 0, 9, 3772383897658983562, 0, 9, 9, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2384
  | decide +kernel

noncomputable def run_root_4_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_2.v).add T3_4.v).add T4_3.v).add v.v) T1_4 T2_2 T3_4 T4_3 v

theorem ok_root_4_3_0 : run_root_4_3 T5_0 suffix2384 = some suffix2384 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2384
  | decide +kernel

theorem ok_root_4_3_1 : run_root_4_3 T5_1 suffix2384 = some suffix2384 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2384
  | decide +kernel

theorem ok_root_4_3_2 : run_root_4_3 T5_2 suffix2384 = some suffix2384 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2384
  | decide +kernel

theorem ok_root_4_3_3 : run_root_4_3 T5_3 suffix2384 = some suffix2384 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2384
  | decide +kernel

theorem ok_root_4_3_4 : run_root_4_3 T5_4 suffix2384 = some suffix2384 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2384
  | decide +kernel

theorem ok_root_4_3_5 : run_root_4_3 T5_5 suffix2384 = some suffix2384 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2384
  | decide +kernel

theorem ok_root_4_3_6 : run_root_4_3 T5_6 suffix2384 = some suffix2384 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2384
  | decide +kernel

theorem ok_root_4_3_7 : run_root_4_3 T5_7 suffix2384 = some suffix2384 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2384
  | decide +kernel

theorem ok_root_4_3_8 : run_root_4_3 T5_8 suffix2384 = some suffix2385 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_8 ([2476987253662143954] ++ tail) = some tail from by
      intro tail
      rfl) suffix2385
  | decide +kernel

theorem ok_root_4_3_9 : run_root_4_3 T5_9 suffix2385 = some suffix2394 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_9 ([0, 0, 1190422368053360794, 2431951295338780526, 0, 2027639196763550850, 1586826959998939838, 2567331966751864378, 2369824133874709398] ++ tail) = some tail from by
      intro tail
      rfl) suffix2394
  | decide +kernel

theorem ok_root_4_3_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_4.l.v).add T4_3.l.v).add T5_10.l.v) T1_4.l T2_2.l T3_4.l T4_3.l T5_10.l suffix2395 = some suffix2402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_4.l.v).add T4_3.l.v).add T5_10.l.v) T1_4.l T2_2.l T3_4.l T4_3.l T5_10.l ([0, 1432150835209080238, 1423143060479192854, 644592576720010526, 996756654345158014, 5, 600844112916118638] ++ tail) = some tail from by
      intro tail
      rfl) suffix2402
  | decide +kernel

theorem ok_root_4_3_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_4.l.v).add T4_3.l.v).add T5_10.r.v) T1_4.l T2_2.l T3_4.l T4_3.l T5_10.r suffix2402 = some suffix2405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_4.l.v).add T4_3.l.v).add T5_10.r.v) T1_4.l T2_2.l T3_4.l T4_3.l T5_10.r ([0, 1425600531052625414, 1024867988643134606] ++ tail) = some tail from by
      intro tail
      rfl) suffix2405
  | decide +kernel

theorem ok_root_4_3_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_4.l.v).add T4_3.r.v).add T5_10.l.v) T1_4.l T2_2.l T3_4.l T4_3.r T5_10.l suffix2405 = some suffix2406 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_4.l.v).add T4_3.r.v).add T5_10.l.v) T1_4.l T2_2.l T3_4.l T4_3.r T5_10.l ([599793006156971510] ++ tail) = some tail from by
      intro tail
      rfl) suffix2406
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_02
