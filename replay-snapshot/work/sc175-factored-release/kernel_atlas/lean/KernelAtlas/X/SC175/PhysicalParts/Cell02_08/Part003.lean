import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_08.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_0_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_8.l T3_3.l T4_0.l T5_11.l suffix1891 = some suffix1904 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_8.l T3_3.l T4_0.l T5_11.l ([0, 8450641657949186, 8002830512467310, 8854472425663798, 8125547042623438, 8670577903348442, 9, 2391408267442150458, 2697020182338059834, 8274960458017846, 8433298353695570, 8731833468570570, 8363127135562998] ++ tail) = some tail from by
      intro tail
      rfl) suffix1904
  | decide +kernel

theorem ok_root_3_0_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_8.l T3_3.l T4_0.l T5_11.r suffix1904 = some suffix1907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_8.l T3_3.l T4_0.l T5_11.r ([0, 1096515678536593406, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1907
  | decide +kernel

theorem ok_root_3_0_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_8.l T3_3.l T4_0.r T5_11.l suffix1907 = some suffix1912 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_8.l T3_3.l T4_0.r T5_11.l ([0, 693550072474533398, 1165202330803585022, 873694263028476658, 3481151416784109566] ++ tail) = some tail from by
      intro tail
      rfl) suffix1912
  | decide +kernel

theorem ok_root_3_0_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_8.l T3_3.l T4_0.r T5_11.r suffix1912 = some suffix1914 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_8.l T3_3.l T4_0.r T5_11.r ([0, 3511511960682840062] ++ tail) = some tail from by
      intro tail
      rfl) suffix1914
  | decide +kernel

theorem ok_root_3_0_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_8.l T3_3.r T4_0.l T5_11.l suffix1914 = some suffix1919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_8.l T3_3.r T4_0.l T5_11.l ([0, 9, 450356966077720834, 9, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1919
  | decide +kernel

theorem ok_root_3_0_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_8.l T3_3.r T4_0.l T5_11.r suffix1919 = some suffix1919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_8.l T3_3.r T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1919
  | decide +kernel

theorem ok_root_3_0_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_8.l T3_3.r T4_0.r T5_11.l suffix1919 = some suffix1922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_8.l T3_3.r T4_0.r T5_11.l ([0, 17, 3521745639376501694] ++ tail) = some tail from by
      intro tail
      rfl) suffix1922
  | decide +kernel

theorem ok_root_3_0_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_8.l T3_3.r T4_0.r T5_11.r suffix1922 = some suffix1923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_8.l T3_3.r T4_0.r T5_11.r ([3619857930961026226] ++ tail) = some tail from by
      intro tail
      rfl) suffix1923
  | decide +kernel

theorem ok_root_3_0_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_8.r T3_3.l T4_0.l T5_11.l suffix1923 = some suffix1924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_8.r T3_3.l T4_0.l T5_11.l ([8627259075759334] ++ tail) = some tail from by
      intro tail
      rfl) suffix1924
  | decide +kernel

theorem ok_root_3_0_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_8.r T3_3.l T4_0.l T5_11.r suffix1924 = some suffix1924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_8.r T3_3.l T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1924
  | decide +kernel

theorem ok_root_3_0_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_8.r T3_3.l T4_0.r T5_11.l suffix1924 = some suffix1924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_8.r T3_3.l T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1924
  | decide +kernel

theorem ok_root_3_0_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_8.r T3_3.l T4_0.r T5_11.r suffix1924 = some suffix1924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_8.r T3_3.l T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1924
  | decide +kernel

theorem ok_root_3_0_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_8.r T3_3.r T4_0.l T5_11.l suffix1924 = some suffix1925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_8.r T3_3.r T4_0.l T5_11.l ([108084681800821722] ++ tail) = some tail from by
      intro tail
      rfl) suffix1925
  | decide +kernel

theorem ok_root_3_0_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_8.r T3_3.r T4_0.l T5_11.r suffix1925 = some suffix1925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_8.r T3_3.r T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1925
  | decide +kernel

theorem ok_root_3_0_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_8.r T3_3.r T4_0.r T5_11.l suffix1925 = some suffix1926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_8.r T3_3.r T4_0.r T5_11.l ([1211465698381097818] ++ tail) = some tail from by
      intro tail
      rfl) suffix1926
  | decide +kernel

theorem ok_root_3_0_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_8.r T3_3.r T4_0.r T5_11.r suffix1926 = some suffix1926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_8.r T3_3.r T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1926
  | decide +kernel

theorem ok_root_3_0_11_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.l.l T5_11.l.l suffix1927 = some suffix1960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.l.l T5_11.l.l ([0, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 71, 71, 71, 71, 71, 747, 71, 747, 71, 71, 71, 71, 71, 747, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix1960
  | decide +kernel

theorem ok_root_3_0_11_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.l.l T5_11.l.r suffix1960 = some suffix1991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.l.l T5_11.l.r ([0, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 303777372058710014, 71, 747, 747, 747, 747, 747] ++ tail) = some tail from by
      intro tail
      rfl) suffix1991
  | decide +kernel

theorem ok_root_3_0_11_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.l.r T5_11.l.l suffix1991 = some suffix2024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.l.r T5_11.l.l ([0, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 71, 71, 747, 747, 747, 747, 747, 747, 71, 71, 71, 747, 71, 747, 747, 747] ++ tail) = some tail from by
      intro tail
      rfl) suffix2024
  | decide +kernel

theorem ok_root_3_0_11_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.l.r T5_11.l.r suffix2024 = some suffix2056 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.l.r T5_11.l.r ([0, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747] ++ tail) = some tail from by
      intro tail
      rfl) suffix2056
  | decide +kernel

theorem ok_root_3_0_11_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.l.l T5_11.l.l suffix2056 = some suffix2089 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.l.l T5_11.l.l ([0, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 8741109546301858, 747, 747, 747] ++ tail) = some tail from by
      intro tail
      rfl) suffix2089
  | decide +kernel

theorem ok_root_3_0_11_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.l.l T5_11.l.r suffix2089 = some suffix2106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.l.l T5_11.l.r ([0, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747] ++ tail) = some tail from by
      intro tail
      rfl) suffix2106
  | decide +kernel

theorem ok_root_3_0_11_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.l.r T5_11.l.l suffix2106 = some suffix2139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.l.r T5_11.l.l ([0, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747] ++ tail) = some tail from by
      intro tail
      rfl) suffix2139
  | decide +kernel

theorem ok_root_3_0_11_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.l.r T5_11.l.r suffix2139 = some suffix2170 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.l.r T5_11.l.r ([0, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747] ++ tail) = some tail from by
      intro tail
      rfl) suffix2170
  | decide +kernel

theorem ok_root_3_0_11_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.l.l T5_11.l.l suffix2170 = some suffix2171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.l.l T5_11.l.l ([8143233785613582] ++ tail) = some tail from by
      intro tail
      rfl) suffix2171
  | decide +kernel

theorem ok_root_3_0_11_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.l.l T5_11.l.r suffix2171 = some suffix2172 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.l.l T5_11.l.r ([7532853799366374] ++ tail) = some tail from by
      intro tail
      rfl) suffix2172
  | decide +kernel

theorem ok_root_3_0_11_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.l.r T5_11.l.l suffix2172 = some suffix2173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.l.r T5_11.l.l ([8468071640301246] ++ tail) = some tail from by
      intro tail
      rfl) suffix2173
  | decide +kernel

theorem ok_root_3_0_11_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.l.r T5_11.l.r suffix2173 = some suffix2174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.l.r T5_11.l.r ([556725345106583550] ++ tail) = some tail from by
      intro tail
      rfl) suffix2174
  | decide +kernel

theorem ok_root_3_0_11_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.l.l T5_11.l.l suffix2174 = some suffix2175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.l.l T5_11.l.l ([8415869212806018] ++ tail) = some tail from by
      intro tail
      rfl) suffix2175
  | decide +kernel

theorem ok_root_3_0_11_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.l.l T5_11.l.r suffix2175 = some suffix2176 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.l.l T5_11.l.r ([7985675918404814] ++ tail) = some tail from by
      intro tail
      rfl) suffix2176
  | decide +kernel

theorem ok_root_3_0_11_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.l.r T5_11.l.l suffix2176 = some suffix2201 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.l.r T5_11.l.l ([0, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 8538388409732158, 747, 747, 747, 17, 747, 747, 747] ++ tail) = some tail from by
      intro tail
      rfl) suffix2201
  | decide +kernel

theorem ok_root_3_0_11_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.l.r T5_11.l.r suffix2201 = some suffix2220 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.l.r T5_11.l.r ([0, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747] ++ tail) = some tail from by
      intro tail
      rfl) suffix2220
  | decide +kernel

theorem ok_root_3_0_11_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.l.l T5_11.l.l suffix2220 = some suffix2253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.l.l T5_11.l.l ([0, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix2253
  | decide +kernel

theorem ok_root_3_0_11_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.l.l T5_11.l.r suffix2253 = some suffix2286 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.l.l T5_11.l.r ([0, 71, 1847399433220427086, 71, 747, 71, 1559727496787053582, 71, 747, 71, 1406270970227371662, 71, 71, 71, 1041998369261817270, 71, 747, 71, 71, 71, 71, 71, 2513685887316093618, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix2286
  | decide +kernel

theorem ok_root_3_0_11_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.l.r T5_11.l.l suffix2286 = some suffix2319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.l.r T5_11.l.l ([0, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix2319
  | decide +kernel

theorem ok_root_3_0_11_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.l.r T5_11.l.r suffix2319 = some suffix2352 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.l.r T5_11.l.r ([0, 71, 747, 71, 747, 71, 747, 747, 451, 71, 71, 71, 747, 71, 747, 71, 747, 71, 71, 71, 71, 71, 71, 71, 451, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix2352
  | decide +kernel

theorem ok_root_3_0_11_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.l.l T5_11.l.l suffix2352 = some suffix2385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.l.l T5_11.l.l ([0, 207, 747, 71, 747, 1111, 1111, 747, 747, 71, 8126284382124882, 71, 71, 8881958301505754, 332446892673063314, 747, 747, 71, 71, 71, 71, 207, 1111, 207, 1111, 71, 71, 71, 71, 207, 1111, 207, 1111] ++ tail) = some tail from by
      intro tail
      rfl) suffix2385
  | decide +kernel

theorem ok_root_3_0_11_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.l.l T5_11.l.r suffix2385 = some suffix2416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.l.l T5_11.l.r ([0, 747, 747, 747, 747, 747, 747, 747, 747, 9, 747, 747, 9, 747, 747, 1983408497071495306, 2289099427109677394, 71, 747, 1111, 9, 747, 747, 71, 1829873097095293690, 71, 747, 1470578415402817786, 9, 747, 747] ++ tail) = some tail from by
      intro tail
      rfl) suffix2416
  | decide +kernel

theorem ok_root_3_0_11_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.l.r T5_11.l.l suffix2416 = some suffix2449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.l.r T5_11.l.l ([0, 747, 747, 747, 747, 747, 747, 747, 747, 71, 71, 747, 747, 747, 747, 747, 747, 71, 71, 71, 71, 1111, 747, 747, 747, 71, 71, 71, 71, 207, 747, 747, 747] ++ tail) = some tail from by
      intro tail
      rfl) suffix2449
  | decide +kernel

theorem ok_root_3_0_11_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.l.r T5_11.l.r suffix2449 = some suffix2482 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.l.r T5_11.l.r ([0, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 71, 747, 747, 451, 747, 747, 747, 747, 71, 71, 71, 747, 747, 747, 747, 747] ++ tail) = some tail from by
      intro tail
      rfl) suffix2482
  | decide +kernel

theorem ok_root_3_0_11_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_3.l.l T4_0.l.l T5_11.l.l suffix2482 = some suffix2515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_3.l.l T4_0.l.l T5_11.l.l ([0, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix2515
  | decide +kernel

theorem ok_root_3_0_11_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_3.l.l T4_0.l.l T5_11.l.r suffix2515 = some suffix2547 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_3.l.l T4_0.l.l T5_11.l.r ([0, 71, 996672102672437150, 71, 71, 71, 591867105077317366, 71, 747, 71, 71, 1086787724314845182, 7181387876306710, 168748642564034558, 71, 555811671492472830, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 1244290917282082430, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix2547
  | decide +kernel

theorem ok_root_3_0_11_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_3.l.l T4_0.l.r T5_11.l.l suffix2547 = some suffix2580 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_3.l.l T4_0.l.r T5_11.l.l ([0, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix2580
  | decide +kernel

theorem ok_root_3_0_11_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_3.l.l T4_0.l.r T5_11.l.r suffix2580 = some suffix2612 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_3.l.l T4_0.l.r T5_11.l.r ([0, 71, 71, 71, 747, 71, 747, 71, 747, 71, 1, 71, 71, 747, 71, 747, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix2612
  | decide +kernel

theorem ok_root_3_0_11_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_3.l.r T4_0.l.l T5_11.l.l suffix2612 = some suffix2645 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_3.l.r T4_0.l.l T5_11.l.l ([0, 8354330846022506, 7959124673932350, 71, 71, 8539057037531738, 8187796970846994, 1111, 747, 8169733331684374, 7866748810628294, 8310144821660766, 7932470815075622, 8319266624039738, 8047034056264658, 8486032004066114, 8161100191730666, 71, 71, 71, 71, 207, 539107116794837594, 207, 1111, 71, 71, 71, 71, 207, 7788077115010118, 207, 7915281672776822] ++ tail) = some tail from by
      intro tail
      rfl) suffix2645
  | decide +kernel

theorem ok_root_3_0_11_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_3.l.r T4_0.l.l T5_11.l.r suffix2645 = some suffix2677 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_3.l.r T4_0.l.l T5_11.l.r ([0, 61523606930836790, 9, 747, 747, 9, 9, 747, 747, 7515441532841374, 9, 7488916233834046, 6909180986118070, 9, 7796628830784702, 9, 71, 1343633982589578382, 71, 71, 1006830910754892450, 9, 1111, 1111, 259005301257293462, 925001536082374094, 71, 1086858444236508790, 529590208000838702, 9, 178371181515541878, 817187712131181870] ++ tail) = some tail from by
      intro tail
      rfl) suffix2677
  | decide +kernel

theorem ok_root_3_0_11_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_3.l.r T4_0.l.r T5_11.l.l suffix2677 = some suffix2710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_3.l.r T4_0.l.r T5_11.l.l ([0, 71, 71, 747, 747, 747, 747, 747, 747, 8503238472649934, 747, 8784138594266518, 747, 8705505293986666, 747, 1111, 747, 71, 71, 71, 71, 207, 71, 1111, 747, 71, 71, 71, 71, 1111, 1111, 1111, 747] ++ tail) = some tail from by
      intro tail
      rfl) suffix2710
  | decide +kernel

theorem ok_root_3_0_11_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_3.l.r T4_0.l.r T5_11.l.r suffix2710 = some suffix2743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_3.l.r T4_0.l.r T5_11.l.r ([0, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 71, 71, 71, 71, 747, 747, 747, 747, 71, 71, 71, 71, 747, 747, 747, 747] ++ tail) = some tail from by
      intro tail
      rfl) suffix2743
  | decide +kernel

theorem ok_root_3_0_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_8.l T3_3.l T4_0.l T5_11.l suffix1926 = some suffix2743 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_8.l T3_3.l T4_0.l T5_11.l suffix1927 = some suffix2743
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2220)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2170)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2056)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1991)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1960)
            · exact ok_root_3_0_11_b16_b0
            · exact ok_root_3_0_11_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2024)
            · exact ok_root_3_0_11_b16_b2
            · exact ok_root_3_0_11_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2089)
            · exact ok_root_3_0_11_b16_b4
            · exact ok_root_3_0_11_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2139)
            · exact ok_root_3_0_11_b16_b6
            · exact ok_root_3_0_11_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2174)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2172)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2171)
            · exact ok_root_3_0_11_b16_b8
            · exact ok_root_3_0_11_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2173)
            · exact ok_root_3_0_11_b16_b10
            · exact ok_root_3_0_11_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2176)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2175)
            · exact ok_root_3_0_11_b16_b12
            · exact ok_root_3_0_11_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2201)
            · exact ok_root_3_0_11_b16_b14
            · exact ok_root_3_0_11_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2482)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2352)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2286)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2253)
            · exact ok_root_3_0_11_b16_b16
            · exact ok_root_3_0_11_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2319)
            · exact ok_root_3_0_11_b16_b18
            · exact ok_root_3_0_11_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2416)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2385)
            · exact ok_root_3_0_11_b16_b20
            · exact ok_root_3_0_11_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2449)
            · exact ok_root_3_0_11_b16_b22
            · exact ok_root_3_0_11_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2612)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2547)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2515)
            · exact ok_root_3_0_11_b16_b24
            · exact ok_root_3_0_11_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2580)
            · exact ok_root_3_0_11_b16_b26
            · exact ok_root_3_0_11_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2677)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2645)
            · exact ok_root_3_0_11_b16_b28
            · exact ok_root_3_0_11_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2710)
            · exact ok_root_3_0_11_b16_b30
            · exact ok_root_3_0_11_b16_b31

theorem ok_root_3_0_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_8.l T3_3.l T4_0.l T5_11.r suffix2743 = some suffix2826 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_8.l T3_3.l T4_0.l T5_11.r ([0, 1388625869548703422, 2288514496559980542, 9, 0, 747, 747, 747, 747, 747, 747, 747, 747, 610004545893396478, 1505675154389729278, 9, 700375536665890814, 2801511643498466462, 3197564407749626910, 3377708058796653662, 3472283556365052802, 2433188141006768786, 0, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 9, 451, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 3553348778219670290, 2135418703499701766, 2846301350311018262, 3206571427533348086, 1685916221513559166, 0, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 2702379675490356326, 747, 747, 747, 747, 747, 747, 1928261916972666406, 747, 747, 747, 747, 747, 2954678011344252086] ++ tail) = some tail from by
      intro tail
      rfl) suffix2826
  | decide +kernel

theorem ok_root_3_0_11_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.r.l T5_11.l.l suffix2827 = some suffix2843 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.r.l T5_11.l.l ([0, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747] ++ tail) = some tail from by
      intro tail
      rfl) suffix2843
  | decide +kernel

theorem ok_root_3_0_11_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.r.l T5_11.l.r suffix2843 = some suffix2863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.r.l T5_11.l.r ([0, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747] ++ tail) = some tail from by
      intro tail
      rfl) suffix2863
  | decide +kernel

theorem ok_root_3_0_11_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.r.r T5_11.l.l suffix2863 = some suffix2863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.r.r T5_11.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2863
  | decide +kernel

theorem ok_root_3_0_11_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.r.r T5_11.l.r suffix2863 = some suffix2864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.r.r T5_11.l.r ([2884451437595597902] ++ tail) = some tail from by
      intro tail
      rfl) suffix2864
  | decide +kernel

theorem ok_root_3_0_11_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.r.l T5_11.l.l suffix2864 = some suffix2889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.r.l T5_11.l.l ([0, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747] ++ tail) = some tail from by
      intro tail
      rfl) suffix2889
  | decide +kernel

theorem ok_root_3_0_11_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.r.l T5_11.l.r suffix2889 = some suffix2916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.r.l T5_11.l.r ([0, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747] ++ tail) = some tail from by
      intro tail
      rfl) suffix2916
  | decide +kernel

theorem ok_root_3_0_11_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.r.r T5_11.l.l suffix2916 = some suffix2917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.r.r T5_11.l.l ([2381564183751813466] ++ tail) = some tail from by
      intro tail
      rfl) suffix2917
  | decide +kernel

theorem ok_root_3_0_11_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.r.r T5_11.l.r suffix2917 = some suffix2918 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.r.r T5_11.l.r ([4173988587081047346] ++ tail) = some tail from by
      intro tail
      rfl) suffix2918
  | decide +kernel

theorem ok_root_3_0_11_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.r.l T5_11.l.l suffix2918 = some suffix2919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.r.l T5_11.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2919
  | decide +kernel

theorem ok_root_3_0_11_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.r.l T5_11.l.r suffix2919 = some suffix2920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.r.l T5_11.l.r ([1686802692732624462] ++ tail) = some tail from by
      intro tail
      rfl) suffix2920
  | decide +kernel

theorem ok_root_3_0_11_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.r.r T5_11.l.l suffix2920 = some suffix2920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.r.r T5_11.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2920
  | decide +kernel

theorem ok_root_3_0_11_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.r.r T5_11.l.r suffix2920 = some suffix2920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.r.r T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2920
  | decide +kernel

theorem ok_root_3_0_11_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.r.l T5_11.l.l suffix2920 = some suffix2928 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.r.l T5_11.l.l ([0, 747, 747, 747, 747, 747, 747, 747] ++ tail) = some tail from by
      intro tail
      rfl) suffix2928
  | decide +kernel

theorem ok_root_3_0_11_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.r.l T5_11.l.r suffix2928 = some suffix2938 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.r.l T5_11.l.r ([0, 747, 747, 747, 747, 747, 747, 747, 747, 747] ++ tail) = some tail from by
      intro tail
      rfl) suffix2938
  | decide +kernel

theorem ok_root_3_0_11_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.r.r T5_11.l.l suffix2938 = some suffix2939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.r.r T5_11.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2939
  | decide +kernel

theorem ok_root_3_0_11_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.r.r T5_11.l.r suffix2939 = some suffix2940 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.r.r T5_11.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2940
  | decide +kernel

theorem ok_root_3_0_11_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.r.l T5_11.l.l suffix2940 = some suffix2972 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.r.l T5_11.l.l ([0, 747, 747, 5, 747, 747, 747, 747, 747, 71, 71, 747, 747, 747, 747, 747, 71, 71, 3046993423484844514, 3280372175088917186, 71, 71, 1111, 747, 71, 71, 5, 5, 71, 71, 1111, 747] ++ tail) = some tail from by
      intro tail
      rfl) suffix2972
  | decide +kernel

theorem ok_root_3_0_11_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.r.l T5_11.l.r suffix2972 = some suffix3005 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.r.l T5_11.l.r ([0, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 71, 747, 3432796071502289730, 3607821357229808554, 747, 451, 747, 747, 71, 71, 5, 5, 71, 747, 747, 747] ++ tail) = some tail from by
      intro tail
      rfl) suffix3005
  | decide +kernel

theorem ok_root_3_0_11_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.r.r T5_11.l.l suffix3005 = some suffix3006 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.r.r T5_11.l.l ([3236197401404381858] ++ tail) = some tail from by
      intro tail
      rfl) suffix3006
  | decide +kernel

theorem ok_root_3_0_11_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.r.r T5_11.l.r suffix3006 = some suffix3007 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.r.r T5_11.l.r ([3473702087177542450] ++ tail) = some tail from by
      intro tail
      rfl) suffix3007
  | decide +kernel

theorem ok_root_3_0_11_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.r.l T5_11.l.l suffix3007 = some suffix3040 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.r.l T5_11.l.l ([0, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 1111, 747, 747, 747, 1111, 747, 747, 71, 1111, 747, 747, 747, 1111, 747] ++ tail) = some tail from by
      intro tail
      rfl) suffix3040
  | decide +kernel

theorem ok_root_3_0_11_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.r.l T5_11.l.r suffix3040 = some suffix3073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.r.l T5_11.l.r ([0, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 451, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747] ++ tail) = some tail from by
      intro tail
      rfl) suffix3073
  | decide +kernel

theorem ok_root_3_0_11_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.r.r T5_11.l.l suffix3073 = some suffix3074 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.r.r T5_11.l.l ([3137715922678028226] ++ tail) = some tail from by
      intro tail
      rfl) suffix3074
  | decide +kernel

theorem ok_root_3_0_11_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.r.r T5_11.l.r suffix3074 = some suffix3095 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.r.r T5_11.l.r ([0, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 1111, 747, 747, 747, 747, 747, 747, 747] ++ tail) = some tail from by
      intro tail
      rfl) suffix3095
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_08
