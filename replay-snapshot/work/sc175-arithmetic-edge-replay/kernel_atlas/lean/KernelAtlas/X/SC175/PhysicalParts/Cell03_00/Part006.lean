import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell03_00.Part005

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_6_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_3.l T2_0.l T3_1.l T4_6.l T5_5.r suffix7630 = some suffix7631 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_3.l T2_0.l T3_1.l T4_6.l T5_5.r ([3914733656264327174] ++ tail) = some tail from by
      intro tail
      rfl) suffix7631
  | decide +kernel

theorem ok_root_1_6_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_3.l T2_0.l T3_1.l T4_6.r T5_5.l suffix7631 = some suffix7706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_3.l T2_0.l T3_1.l T4_6.r T5_5.l ([0, 4608934511379297014, 4410095178159120390, 4609400300150437058, 4608978225665900998, 4609620614558012206, 0, 767, 767, 767, 767, 311, 311, 311, 767, 767, 767, 767, 767, 311, 311, 311, 767, 711, 767, 711, 311, 711, 311, 1, 711, 767, 711, 767, 311, 711, 311, 767, 4005012897903058950, 4384142364824158214, 1, 4104338698178682886, 4609611543926543366, 1, 0, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 3753172087324057606, 4060155990854852614, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix7706
  | decide +kernel

theorem ok_root_1_6_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_3.l T2_0.l T3_1.l T4_6.r T5_5.r suffix7706 = some suffix7707 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_3.l T2_0.l T3_1.l T4_6.r T5_5.r ([3136698147555155974] ++ tail) = some tail from by
      intro tail
      rfl) suffix7707
  | decide +kernel

theorem ok_root_1_6_5_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_6.l.l T5_5.l.l suffix7708 = some suffix7709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_6.l.l T5_5.l.l ([2801246067392717882] ++ tail) = some tail from by
      intro tail
      rfl) suffix7709
  | decide +kernel

theorem ok_root_1_6_5_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_6.l.l T5_5.l.r suffix7709 = some suffix7710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_6.l.l T5_5.l.r ([2810253283835929422] ++ tail) = some tail from by
      intro tail
      rfl) suffix7710
  | decide +kernel

theorem ok_root_1_6_5_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_6.l.r T5_5.l.l suffix7710 = some suffix7711 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_6.l.r T5_5.l.l ([2990397784377082094] ++ tail) = some tail from by
      intro tail
      rfl) suffix7711
  | decide +kernel

theorem ok_root_1_6_5_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_6.l.r T5_5.l.r suffix7711 = some suffix7712 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_6.l.r T5_5.l.r ([2963376092174131278] ++ tail) = some tail from by
      intro tail
      rfl) suffix7712
  | decide +kernel

theorem ok_root_1_6_5_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_6.l.l T5_5.l.l suffix7712 = some suffix7713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_6.l.l T5_5.l.l ([1396123932221043834] ++ tail) = some tail from by
      intro tail
      rfl) suffix7713
  | decide +kernel

theorem ok_root_1_6_5_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_6.l.l T5_5.l.r suffix7713 = some suffix7713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_6.l.l T5_5.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7713
  | decide +kernel

theorem ok_root_1_6_5_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_6.l.r T5_5.l.l suffix7713 = some suffix7714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_6.l.r T5_5.l.l ([1351088425557119446] ++ tail) = some tail from by
      intro tail
      rfl) suffix7714
  | decide +kernel

theorem ok_root_1_6_5_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_6.l.r T5_5.l.r suffix7714 = some suffix7714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_6.l.r T5_5.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7714
  | decide +kernel

theorem ok_root_1_6_5_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_6.l.l T5_5.l.l suffix7714 = some suffix7747 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_6.l.l T5_5.l.l ([0, 623, 623, 311, 623, 311, 623, 311, 311, 623, 623, 311, 623, 623, 623, 311, 311, 623, 623, 311, 623, 623, 623, 311, 623, 623, 623, 311, 623, 623, 623, 311, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix7747
  | decide +kernel

theorem ok_root_1_6_5_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_6.l.l T5_5.l.r suffix7747 = some suffix7748 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_6.l.l T5_5.l.r ([2666137829547738094] ++ tail) = some tail from by
      intro tail
      rfl) suffix7748
  | decide +kernel

theorem ok_root_1_6_5_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_6.l.r T5_5.l.l suffix7748 = some suffix7781 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_6.l.r T5_5.l.l ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix7781
  | decide +kernel

theorem ok_root_1_6_5_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_6.l.r T5_5.l.r suffix7781 = some suffix7782 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_6.l.r T5_5.l.r ([2828268017504223246] ++ tail) = some tail from by
      intro tail
      rfl) suffix7782
  | decide +kernel

theorem ok_root_1_6_5_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_6.l.l T5_5.l.l suffix7782 = some suffix7807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_6.l.l T5_5.l.l ([0, 17, 311, 311, 623, 623, 311, 311, 17, 311, 17, 623, 17, 311, 887217715645559246, 17, 311, 623, 623, 311, 623, 5642459652322698, 17, 311, 68275272297698278] ++ tail) = some tail from by
      intro tail
      rfl) suffix7807
  | decide +kernel

theorem ok_root_1_6_5_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_6.l.l T5_5.l.r suffix7807 = some suffix7808 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_6.l.l T5_5.l.r ([1261015848944415834] ++ tail) = some tail from by
      intro tail
      rfl) suffix7808
  | decide +kernel

theorem ok_root_1_6_5_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_6.l.r T5_5.l.l suffix7808 = some suffix7839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_6.l.r T5_5.l.l ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix7839
  | decide +kernel

theorem ok_root_1_6_5_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_6.l.r T5_5.l.r suffix7839 = some suffix7840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_6.l.r T5_5.l.r ([1170944423316246878] ++ tail) = some tail from by
      intro tail
      rfl) suffix7840
  | decide +kernel

theorem ok_root_1_6_5_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_6.l.l T5_5.l.l suffix7840 = some suffix7841 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_6.l.l T5_5.l.l ([2612121615330648582] ++ tail) = some tail from by
      intro tail
      rfl) suffix7841
  | decide +kernel

theorem ok_root_1_6_5_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_6.l.l T5_5.l.r suffix7841 = some suffix7842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_6.l.l T5_5.l.r ([2711174341460713806] ++ tail) = some tail from by
      intro tail
      rfl) suffix7842
  | decide +kernel

theorem ok_root_1_6_5_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_6.l.r T5_5.l.l suffix7842 = some suffix7843 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_6.l.r T5_5.l.l ([2747792867218358278] ++ tail) = some tail from by
      intro tail
      rfl) suffix7843
  | decide +kernel

theorem ok_root_1_6_5_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_6.l.r T5_5.l.r suffix7843 = some suffix7844 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_6.l.r T5_5.l.r ([2765798284892733446] ++ tail) = some tail from by
      intro tail
      rfl) suffix7844
  | decide +kernel

theorem ok_root_1_6_5_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_6.l.l T5_5.l.l suffix7844 = some suffix7845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_6.l.l T5_5.l.l ([779131324630471302] ++ tail) = some tail from by
      intro tail
      rfl) suffix7845
  | decide +kernel

theorem ok_root_1_6_5_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_6.l.l T5_5.l.r suffix7845 = some suffix7845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_6.l.l T5_5.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7845
  | decide +kernel

theorem ok_root_1_6_5_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_6.l.r T5_5.l.l suffix7845 = some suffix7846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_6.l.r T5_5.l.l ([995691340794335342] ++ tail) = some tail from by
      intro tail
      rfl) suffix7846
  | decide +kernel

theorem ok_root_1_6_5_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_6.l.r T5_5.l.r suffix7846 = some suffix7846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_6.l.r T5_5.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7846
  | decide +kernel

theorem ok_root_1_6_5_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.l.r T3_1.r.l T4_6.l.l T5_5.l.l suffix7846 = some suffix7879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.l.r T3_1.r.l T4_6.l.l T5_5.l.l ([0, 623, 623, 623, 623, 623, 623, 623, 623, 391, 391, 623, 391, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 391, 391, 391, 391, 391, 391, 623, 391] ++ tail) = some tail from by
      intro tail
      rfl) suffix7879
  | decide +kernel

theorem ok_root_1_6_5_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.l.r T3_1.r.l T4_6.l.l T5_5.l.r suffix7879 = some suffix7880 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.l.r T3_1.r.l T4_6.l.l T5_5.l.r ([2414033274053460462] ++ tail) = some tail from by
      intro tail
      rfl) suffix7880
  | decide +kernel

theorem ok_root_1_6_5_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.l.r T3_1.r.l T4_6.l.r T5_5.l.l suffix7880 = some suffix7913 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.l.r T3_1.r.l T4_6.l.r T5_5.l.l ([0, 311, 623, 311, 711, 311, 623, 311, 311, 311, 623, 311, 311, 311, 311, 311, 311, 623, 623, 711, 711, 623, 623, 311, 711, 623, 391, 623, 623, 623, 623, 311, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix7913
  | decide +kernel

theorem ok_root_1_6_5_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.l.r T3_1.r.l T4_6.l.r T5_5.l.r suffix7913 = some suffix7914 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.l.r T3_1.r.l T4_6.l.r T5_5.l.r ([2540750176183435270] ++ tail) = some tail from by
      intro tail
      rfl) suffix7914
  | decide +kernel

theorem ok_root_1_6_5_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.l.r T3_1.r.r T4_6.l.l T5_5.l.l suffix7914 = some suffix7947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.l.r T3_1.r.r T4_6.l.l T5_5.l.l ([0, 623, 725088146256917006, 623, 689059503873659182, 5268823619892242, 17, 14364018105897910, 302224958719759038, 623, 623, 623, 623, 5800720548476306, 5286381437776970, 623, 5365597764285414, 1351, 1351, 1119, 563125874367361286, 5488639953753146, 149164144015176470, 5550264111002574, 212311295771259574, 623, 623, 623, 623, 1351, 1351, 1119, 5541442248152062] ++ tail) = some tail from by
      intro tail
      rfl) suffix7947
  | decide +kernel

theorem ok_root_1_6_5_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.l.r T3_1.r.r T4_6.l.l T5_5.l.r suffix7947 = some suffix7948 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.l.r T3_1.r.r T4_6.l.l T5_5.l.r ([644023181224333958] ++ tail) = some tail from by
      intro tail
      rfl) suffix7948
  | decide +kernel

theorem ok_root_1_6_5_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.l.r T3_1.r.r T4_6.l.r T5_5.l.l suffix7948 = some suffix7981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.l.r T3_1.r.r T4_6.l.r T5_5.l.l ([0, 311, 311, 311, 311, 311, 347366508067787358, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 711, 662328211421458566, 311, 711, 5594296090612574, 266442452204761686, 311, 320556016460616166, 623, 623, 311, 311, 1119, 5585482817688454, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix7981
  | decide +kernel

theorem ok_root_1_6_5_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.l.r T3_1.r.r T4_6.l.r T5_5.l.r suffix7981 = some suffix7982 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.l.r T3_1.r.r T4_6.l.r T5_5.l.r ([824528123767746566] ++ tail) = some tail from by
      intro tail
      rfl) suffix7982
  | decide +kernel

theorem ok_root_1_6_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_3.l T2_0.l T3_1.r T4_6.l T5_5.l suffix7707 = some suffix7982 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_0.l T3_1.r T4_6.l T5_5.l suffix7708 = some suffix7982
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7840)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7714)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7712)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7710)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7709)
            · exact ok_root_1_6_5_b4_b0
            · exact ok_root_1_6_5_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7711)
            · exact ok_root_1_6_5_b4_b2
            · exact ok_root_1_6_5_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7713)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7713)
            · exact ok_root_1_6_5_b4_b4
            · exact ok_root_1_6_5_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7714)
            · exact ok_root_1_6_5_b4_b6
            · exact ok_root_1_6_5_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7782)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7748)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7747)
            · exact ok_root_1_6_5_b4_b8
            · exact ok_root_1_6_5_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7781)
            · exact ok_root_1_6_5_b4_b10
            · exact ok_root_1_6_5_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7808)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7807)
            · exact ok_root_1_6_5_b4_b12
            · exact ok_root_1_6_5_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7839)
            · exact ok_root_1_6_5_b4_b14
            · exact ok_root_1_6_5_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7846)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7844)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7842)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7841)
            · exact ok_root_1_6_5_b4_b16
            · exact ok_root_1_6_5_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7843)
            · exact ok_root_1_6_5_b4_b18
            · exact ok_root_1_6_5_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7845)
            · exact ok_root_1_6_5_b4_b20
            · exact ok_root_1_6_5_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7846)
            · exact ok_root_1_6_5_b4_b22
            · exact ok_root_1_6_5_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7914)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7880)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7879)
            · exact ok_root_1_6_5_b4_b24
            · exact ok_root_1_6_5_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7913)
            · exact ok_root_1_6_5_b4_b26
            · exact ok_root_1_6_5_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7948)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7947)
            · exact ok_root_1_6_5_b4_b28
            · exact ok_root_1_6_5_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7981)
            · exact ok_root_1_6_5_b4_b30
            · exact ok_root_1_6_5_b4_b31

theorem ok_root_1_6_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_3.l T2_0.l T3_1.r T4_6.l T5_5.r suffix7982 = some suffix7983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_3.l T2_0.l T3_1.r T4_6.l T5_5.r ([2612095235046879398] ++ tail) = some tail from by
      intro tail
      rfl) suffix7983
  | decide +kernel

theorem ok_root_1_6_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_3.l T2_0.l T3_1.r T4_6.r T5_5.l suffix7983 = some suffix8117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_3.l T2_0.l T3_1.r T4_6.r T5_5.l ([0, 2991127975550263302, 1540670755689795590, 0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 2775192494557388806, 4054620648219914534, 2793747860987453446, 0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 1450818510782107654, 1190555586274168894, 1784704741175291910, 2793501738267934726, 1433173565317173254, 0, 311, 311, 311, 711, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 711, 711, 711, 711, 311, 711, 311, 711, 711, 711, 711, 711, 311, 311, 311, 311, 2604464744134475782, 3339203616989020454, 1, 0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 1361212608009981958, 1123326935753535494, 1721962132321554438] ++ tail) = some tail from by
      intro tail
      rfl) suffix8117
  | decide +kernel

theorem ok_root_1_6_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_3.l T2_0.l T3_1.r T4_6.r T5_5.r suffix8117 = some suffix8118 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_3.l T2_0.l T3_1.r T4_6.r T5_5.r ([2676909254051192838] ++ tail) = some tail from by
      intro tail
      rfl) suffix8118
  | decide +kernel

theorem ok_root_1_6_5_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.l.l T4_6.l.l T5_5.l.l suffix8119 = some suffix8120 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.l.l T4_6.l.l T5_5.l.l ([4339297413157960202] ++ tail) = some tail from by
      intro tail
      rfl) suffix8120
  | decide +kernel

theorem ok_root_1_6_5_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.l.l T4_6.l.l T5_5.l.r suffix8120 = some suffix8121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.l.l T4_6.l.l T5_5.l.r ([4347917584794028090] ++ tail) = some tail from by
      intro tail
      rfl) suffix8121
  | decide +kernel

theorem ok_root_1_6_5_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.l.l T4_6.l.r T5_5.l.l suffix8121 = some suffix8122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.l.l T4_6.l.r T5_5.l.l ([4609698366308890818] ++ tail) = some tail from by
      intro tail
      rfl) suffix8122
  | decide +kernel

theorem ok_root_1_6_5_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.l.l T4_6.l.r T5_5.l.r suffix8122 = some suffix8123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.l.l T4_6.l.r T5_5.l.r ([4609241013013251650] ++ tail) = some tail from by
      intro tail
      rfl) suffix8123
  | decide +kernel

theorem ok_root_1_6_5_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.l.r T4_6.l.l T5_5.l.l suffix8123 = some suffix8156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.l.r T4_6.l.l T5_5.l.l ([0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 391, 391, 623, 623, 391, 391, 623, 623, 391, 391, 623, 623, 391, 391, 623, 391] ++ tail) = some tail from by
      intro tail
      rfl) suffix8156
  | decide +kernel

theorem ok_root_1_6_5_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.l.r T4_6.l.l T5_5.l.r suffix8156 = some suffix8184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.l.r T4_6.l.l T5_5.l.r ([0, 623, 623, 623, 623, 3950410266299958134, 623, 623, 13, 623, 623, 4229844029738222682, 623, 4545364001023100122, 623, 4572394549499167794, 623, 623, 623, 623, 623, 13, 623, 4608757271383680370, 391, 623, 623, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix8184
  | decide +kernel

theorem ok_root_1_6_5_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.l.r T4_6.l.r T5_5.l.l suffix8184 = some suffix8217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.l.r T4_6.l.r T5_5.l.l ([0, 623, 623, 623, 623, 311, 623, 311, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 311, 623, 623, 623, 623, 623, 623, 623, 623, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix8217
  | decide +kernel

theorem ok_root_1_6_5_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.l.r T4_6.l.r T5_5.l.r suffix8217 = some suffix8250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.l.r T4_6.l.r T5_5.l.r ([0, 623, 767, 767, 767, 623, 767, 767, 767, 623, 767, 767, 767, 623, 767, 623, 767, 623, 767, 767, 767, 623, 623, 623, 767, 623, 767, 623, 767, 623, 623, 623, 767] ++ tail) = some tail from by
      intro tail
      rfl) suffix8250
  | decide +kernel

theorem ok_root_1_6_5_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.l.l T4_6.l.l T5_5.l.l suffix8250 = some suffix8251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.l.l T4_6.l.l T5_5.l.l ([3988333301077150490] ++ tail) = some tail from by
      intro tail
      rfl) suffix8251
  | decide +kernel

theorem ok_root_1_6_5_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.l.l T4_6.l.l T5_5.l.r suffix8251 = some suffix8252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.l.l T4_6.l.l T5_5.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix8252
  | decide +kernel

theorem ok_root_1_6_5_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.l.l T4_6.l.r T5_5.l.l suffix8252 = some suffix8253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.l.l T4_6.l.r T5_5.l.l ([4384922746942659258] ++ tail) = some tail from by
      intro tail
      rfl) suffix8253
  | decide +kernel

theorem ok_root_1_6_5_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.l.l T4_6.l.r T5_5.l.r suffix8253 = some suffix8254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.l.l T4_6.l.r T5_5.l.r ([4366477340513003642] ++ tail) = some tail from by
      intro tail
      rfl) suffix8254
  | decide +kernel

theorem ok_root_1_6_5_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.l.r T4_6.l.l T5_5.l.l suffix8254 = some suffix8284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.l.r T4_6.l.l T5_5.l.l ([0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 391, 623, 623, 623, 623, 623, 623, 623, 623, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix8284
  | decide +kernel

theorem ok_root_1_6_5_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.l.r T4_6.l.l T5_5.l.r suffix8284 = some suffix8300 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.l.r T4_6.l.l T5_5.l.r ([0, 623, 623, 623, 1435, 623, 623, 623, 13, 623, 623, 623, 623, 623, 623, 1435] ++ tail) = some tail from by
      intro tail
      rfl) suffix8300
  | decide +kernel

theorem ok_root_1_6_5_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.l.r T4_6.l.r T5_5.l.l suffix8300 = some suffix8333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.l.r T4_6.l.r T5_5.l.l ([0, 623, 623, 623, 767, 623, 623, 623, 623, 623, 767, 767, 767, 623, 623, 623, 767, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 767, 623, 623, 623, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix8333
  | decide +kernel

theorem ok_root_1_6_5_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.l.r T4_6.l.r T5_5.l.r suffix8333 = some suffix8365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.l.r T4_6.l.r T5_5.l.r ([0, 767, 767, 767, 767, 623, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 623, 767, 767, 767, 623, 623, 623, 767, 767, 767, 767, 767, 623, 767, 623, 767] ++ tail) = some tail from by
      intro tail
      rfl) suffix8365
  | decide +kernel

theorem ok_root_1_6_5_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.l.l T4_6.l.l T5_5.l.l suffix8365 = some suffix8366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.l.l T4_6.l.l T5_5.l.l ([4429554123809552786] ++ tail) = some tail from by
      intro tail
      rfl) suffix8366
  | decide +kernel

theorem ok_root_1_6_5_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.l.l T4_6.l.l T5_5.l.r suffix8366 = some suffix8367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.l.l T4_6.l.l T5_5.l.r ([4438156703268026258] ++ tail) = some tail from by
      intro tail
      rfl) suffix8367
  | decide +kernel

theorem ok_root_1_6_5_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.l.l T4_6.l.r T5_5.l.l suffix8367 = some suffix8368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.l.l T4_6.l.r T5_5.l.l ([4609883221826893834] ++ tail) = some tail from by
      intro tail
      rfl) suffix8368
  | decide +kernel

theorem ok_root_1_6_5_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.l.l T4_6.l.r T5_5.l.r suffix8368 = some suffix8369 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.l.l T4_6.l.r T5_5.l.r ([4609443460700566898] ++ tail) = some tail from by
      intro tail
      rfl) suffix8369
  | decide +kernel

theorem ok_root_1_6_5_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.l.r T4_6.l.l T5_5.l.l suffix8369 = some suffix8402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.l.r T4_6.l.l T5_5.l.l ([0, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391] ++ tail) = some tail from by
      intro tail
      rfl) suffix8402
  | decide +kernel

theorem ok_root_1_6_5_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.l.r T4_6.l.l T5_5.l.r suffix8402 = some suffix8435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.l.r T4_6.l.l T5_5.l.r ([0, 391, 391, 391, 4572464961192952838, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391] ++ tail) = some tail from by
      intro tail
      rfl) suffix8435
  | decide +kernel

theorem ok_root_1_6_5_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.l.r T4_6.l.r T5_5.l.l suffix8435 = some suffix8468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.l.r T4_6.l.r T5_5.l.l ([0, 623, 391, 623, 623, 391, 391, 623, 623, 391, 391, 623, 623, 391, 391, 623, 623, 391, 391, 623, 623, 391, 391, 623, 391, 391, 391, 623, 391, 391, 391, 391, 391] ++ tail) = some tail from by
      intro tail
      rfl) suffix8468
  | decide +kernel

theorem ok_root_1_6_5_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.l.r T4_6.l.r T5_5.l.r suffix8468 = some suffix8501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.l.r T4_6.l.r T5_5.l.r ([0, 623, 4590497115097244486, 623, 767, 391, 623, 623, 767, 391, 4608836676713825434, 623, 767, 391, 391, 623, 623, 391, 391, 4608933811610113014, 4608599689276875342, 391, 391, 391, 3995754538146169134, 391, 391, 391, 4608924869547066294, 391, 391, 391, 391] ++ tail) = some tail from by
      intro tail
      rfl) suffix8501
  | decide +kernel

theorem ok_root_1_6_5_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.l.l T4_6.l.l T5_5.l.l suffix8501 = some suffix8502 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.l.l T4_6.l.l T5_5.l.l ([4033510034939665114] ++ tail) = some tail from by
      intro tail
      rfl) suffix8502
  | decide +kernel

theorem ok_root_1_6_5_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.l.l T4_6.l.l T5_5.l.r suffix8502 = some suffix8503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.l.l T4_6.l.l T5_5.l.r ([4006145390009280818] ++ tail) = some tail from by
      intro tail
      rfl) suffix8503
  | decide +kernel

theorem ok_root_1_6_5_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.l.l T4_6.l.r T5_5.l.l suffix8503 = some suffix8504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.l.l T4_6.l.r T5_5.l.l ([4484195452933601874] ++ tail) = some tail from by
      intro tail
      rfl) suffix8504
  | decide +kernel

theorem ok_root_1_6_5_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.l.l T4_6.l.r T5_5.l.r suffix8504 = some suffix8505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.l.l T4_6.l.r T5_5.l.r ([4474722061411833810] ++ tail) = some tail from by
      intro tail
      rfl) suffix8505
  | decide +kernel

theorem ok_root_1_6_5_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.l.r T4_6.l.l T5_5.l.l suffix8505 = some suffix8538 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.l.r T4_6.l.l T5_5.l.l ([0, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 623, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391] ++ tail) = some tail from by
      intro tail
      rfl) suffix8538
  | decide +kernel

theorem ok_root_1_6_5_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.l.r T4_6.l.l T5_5.l.r suffix8538 = some suffix8567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.l.r T4_6.l.l T5_5.l.r ([0, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391] ++ tail) = some tail from by
      intro tail
      rfl) suffix8567
  | decide +kernel

theorem ok_root_1_6_5_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.l.r T4_6.l.r T5_5.l.l suffix8567 = some suffix8600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.l.r T4_6.l.r T5_5.l.l ([0, 623, 391, 623, 623, 391, 391, 623, 623, 623, 623, 623, 623, 623, 391, 623, 623, 391, 391, 623, 391, 391, 391, 391, 391, 391, 391, 623, 623, 391, 391, 623, 391] ++ tail) = some tail from by
      intro tail
      rfl) suffix8600
  | decide +kernel

theorem ok_root_1_6_5_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.l.r T4_6.l.r T5_5.l.r suffix8600 = some suffix8633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.l.r T4_6.l.r T5_5.l.r ([0, 391, 4609170653060277762, 623, 767, 391, 391, 623, 623, 623, 13, 767, 767, 391, 391, 623, 767, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 4609566468278695586, 391, 391, 391, 391] ++ tail) = some tail from by
      intro tail
      rfl) suffix8633
  | decide +kernel

theorem ok_root_1_6_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_3.l T2_0.r T3_1.l T4_6.l T5_5.l suffix8118 = some suffix8633 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_0.r T3_1.l T4_6.l T5_5.l suffix8119 = some suffix8633
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8365)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8250)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8123)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8121)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8120)
            · exact ok_root_1_6_5_b8_b0
            · exact ok_root_1_6_5_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8122)
            · exact ok_root_1_6_5_b8_b2
            · exact ok_root_1_6_5_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8184)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8156)
            · exact ok_root_1_6_5_b8_b4
            · exact ok_root_1_6_5_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8217)
            · exact ok_root_1_6_5_b8_b6
            · exact ok_root_1_6_5_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8254)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8252)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8251)
            · exact ok_root_1_6_5_b8_b8
            · exact ok_root_1_6_5_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8253)
            · exact ok_root_1_6_5_b8_b10
            · exact ok_root_1_6_5_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8300)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8284)
            · exact ok_root_1_6_5_b8_b12
            · exact ok_root_1_6_5_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8333)
            · exact ok_root_1_6_5_b8_b14
            · exact ok_root_1_6_5_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8501)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8369)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8367)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8366)
            · exact ok_root_1_6_5_b8_b16
            · exact ok_root_1_6_5_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8368)
            · exact ok_root_1_6_5_b8_b18
            · exact ok_root_1_6_5_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8435)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8402)
            · exact ok_root_1_6_5_b8_b20
            · exact ok_root_1_6_5_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8468)
            · exact ok_root_1_6_5_b8_b22
            · exact ok_root_1_6_5_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8505)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8503)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8502)
            · exact ok_root_1_6_5_b8_b24
            · exact ok_root_1_6_5_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8504)
            · exact ok_root_1_6_5_b8_b26
            · exact ok_root_1_6_5_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8567)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8538)
            · exact ok_root_1_6_5_b8_b28
            · exact ok_root_1_6_5_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8600)
            · exact ok_root_1_6_5_b8_b30
            · exact ok_root_1_6_5_b8_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_00
