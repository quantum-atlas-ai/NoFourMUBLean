import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell03_00.Part006

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_6_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_3.l T2_0.r T3_1.l T4_6.l T5_5.r suffix8633 = some suffix8643 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_3.l T2_0.r T3_1.l T4_6.l T5_5.r ([0, 4022511123543672026, 4220793189321277814, 3906081036464752474, 4590610587966202806, 3842684003955991550, 4049986471717773454, 4528369433320899946, 3870201773270353490, 4446759506186961494] ++ tail) = some tail from by
      intro tail
      rfl) suffix8643
  | decide +kernel

theorem ok_root_1_6_5_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.l.l T4_6.r.l T5_5.l.l suffix8644 = some suffix8645 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.l.l T4_6.r.l T5_5.l.l ([4609918818096674554] ++ tail) = some tail from by
      intro tail
      rfl) suffix8645
  | decide +kernel

theorem ok_root_1_6_5_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.l.l T4_6.r.l T5_5.l.r suffix8645 = some suffix8646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.l.l T4_6.r.l T5_5.l.r ([4609452703151678470] ++ tail) = some tail from by
      intro tail
      rfl) suffix8646
  | decide +kernel

theorem ok_root_1_6_5_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.l.l T4_6.r.r T5_5.l.l suffix8646 = some suffix8647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.l.l T4_6.r.r T5_5.l.l ([4610156806227563858] ++ tail) = some tail from by
      intro tail
      rfl) suffix8647
  | decide +kernel

theorem ok_root_1_6_5_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.l.l T4_6.r.r T5_5.l.r suffix8647 = some suffix8648 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.l.l T4_6.r.r T5_5.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix8648
  | decide +kernel

theorem ok_root_1_6_5_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.l.r T4_6.r.l T5_5.l.l suffix8648 = some suffix8681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.l.r T4_6.r.l T5_5.l.l ([0, 767, 767, 767, 767, 311, 767, 311, 767, 767, 767, 767, 767, 767, 767, 767, 767, 711, 767, 767, 767, 311, 623, 311, 767, 767, 767, 767, 767, 623, 623, 767, 767] ++ tail) = some tail from by
      intro tail
      rfl) suffix8681
  | decide +kernel

theorem ok_root_1_6_5_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.l.r T4_6.r.l T5_5.l.r suffix8681 = some suffix8712 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.l.r T4_6.r.l T5_5.l.r ([0, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767] ++ tail) = some tail from by
      intro tail
      rfl) suffix8712
  | decide +kernel

theorem ok_root_1_6_5_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.l.r T4_6.r.r T5_5.l.l suffix8712 = some suffix8737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.l.r T4_6.r.r T5_5.l.l ([0, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767] ++ tail) = some tail from by
      intro tail
      rfl) suffix8737
  | decide +kernel

theorem ok_root_1_6_5_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.l.r T4_6.r.r T5_5.l.r suffix8737 = some suffix8749 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.l.r T4_6.r.r T5_5.l.r ([0, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767] ++ tail) = some tail from by
      intro tail
      rfl) suffix8749
  | decide +kernel

theorem ok_root_1_6_5_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.l.l T4_6.r.l T5_5.l.l suffix8749 = some suffix8750 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.l.l T4_6.r.l T5_5.l.l ([4610428535571069306] ++ tail) = some tail from by
      intro tail
      rfl) suffix8750
  | decide +kernel

theorem ok_root_1_6_5_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.l.l T4_6.r.l T5_5.l.r suffix8750 = some suffix8751 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.l.l T4_6.r.l T5_5.l.r ([4609909575486842498] ++ tail) = some tail from by
      intro tail
      rfl) suffix8751
  | decide +kernel

theorem ok_root_1_6_5_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.l.l T4_6.r.r T5_5.l.l suffix8751 = some suffix8752 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.l.l T4_6.r.r T5_5.l.l ([4610697382932920282] ++ tail) = some tail from by
      intro tail
      rfl) suffix8752
  | decide +kernel

theorem ok_root_1_6_5_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.l.l T4_6.r.r T5_5.l.r suffix8752 = some suffix8753 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.l.l T4_6.r.r T5_5.l.r ([4610174050655896682] ++ tail) = some tail from by
      intro tail
      rfl) suffix8753
  | decide +kernel

theorem ok_root_1_6_5_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.l.r T4_6.r.l T5_5.l.l suffix8753 = some suffix8786 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.l.r T4_6.r.l T5_5.l.l ([0, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 623, 623, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767] ++ tail) = some tail from by
      intro tail
      rfl) suffix8786
  | decide +kernel

theorem ok_root_1_6_5_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.l.r T4_6.r.l T5_5.l.r suffix8786 = some suffix8818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.l.r T4_6.r.l T5_5.l.r ([0, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767] ++ tail) = some tail from by
      intro tail
      rfl) suffix8818
  | decide +kernel

theorem ok_root_1_6_5_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.l.r T4_6.r.r T5_5.l.l suffix8818 = some suffix8819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.l.r T4_6.r.r T5_5.l.l ([4610997552397849418] ++ tail) = some tail from by
      intro tail
      rfl) suffix8819
  | decide +kernel

theorem ok_root_1_6_5_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.l.r T4_6.r.r T5_5.l.r suffix8819 = some suffix8839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.l.r T4_6.r.r T5_5.l.r ([0, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767] ++ tail) = some tail from by
      intro tail
      rfl) suffix8839
  | decide +kernel

theorem ok_root_1_6_5_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.l.l T4_6.r.l T5_5.l.l suffix8839 = some suffix8840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.l.l T4_6.r.l T5_5.l.l ([4610086090052122170] ++ tail) = some tail from by
      intro tail
      rfl) suffix8840
  | decide +kernel

theorem ok_root_1_6_5_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.l.l T4_6.r.l T5_5.l.r suffix8840 = some suffix8841 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.l.l T4_6.r.l T5_5.l.r ([4609628771158250286] ++ tail) = some tail from by
      intro tail
      rfl) suffix8841
  | decide +kernel

theorem ok_root_1_6_5_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.l.l T4_6.r.r T5_5.l.l suffix8841 = some suffix8842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.l.l T4_6.r.r T5_5.l.l ([4610297698527425666] ++ tail) = some tail from by
      intro tail
      rfl) suffix8842
  | decide +kernel

theorem ok_root_1_6_5_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.l.l T4_6.r.r T5_5.l.r suffix8842 = some suffix8842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.l.l T4_6.r.r T5_5.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8842
  | decide +kernel

theorem ok_root_1_6_5_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.l.r T4_6.r.l T5_5.l.l suffix8842 = some suffix8875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.l.r T4_6.r.l T5_5.l.l ([0, 711, 711, 711, 767, 623, 623, 711, 711, 623, 767, 767, 767, 623, 623, 711, 767, 711, 711, 711, 711, 623, 623, 711, 711, 711, 711, 711, 767, 623, 623, 711, 711] ++ tail) = some tail from by
      intro tail
      rfl) suffix8875
  | decide +kernel

theorem ok_root_1_6_5_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.l.r T4_6.r.l T5_5.l.r suffix8875 = some suffix8905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.l.r T4_6.r.l T5_5.l.r ([0, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 623, 767, 767, 767, 4608969163452388174, 1, 767, 711, 1, 711, 767, 767, 767, 767, 623, 767, 767, 767] ++ tail) = some tail from by
      intro tail
      rfl) suffix8905
  | decide +kernel

theorem ok_root_1_6_5_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.l.r T4_6.r.r T5_5.l.l suffix8905 = some suffix8906 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.l.r T4_6.r.r T5_5.l.l ([4610663620706914342] ++ tail) = some tail from by
      intro tail
      rfl) suffix8906
  | decide +kernel

theorem ok_root_1_6_5_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.l.r T4_6.r.r T5_5.l.r suffix8906 = some suffix8907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.l.r T4_6.r.r T5_5.l.r ([3726906987219001350] ++ tail) = some tail from by
      intro tail
      rfl) suffix8907
  | decide +kernel

theorem ok_root_1_6_5_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.l.l T4_6.r.l T5_5.l.l suffix8907 = some suffix8908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.l.l T4_6.r.l T5_5.l.l ([4610573808720787658] ++ tail) = some tail from by
      intro tail
      rfl) suffix8908
  | decide +kernel

theorem ok_root_1_6_5_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.l.l T4_6.r.l T5_5.l.r suffix8908 = some suffix8909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.l.l T4_6.r.l T5_5.l.r ([4610059255247893946] ++ tail) = some tail from by
      intro tail
      rfl) suffix8909
  | decide +kernel

theorem ok_root_1_6_5_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.l.l T4_6.r.r T5_5.l.l suffix8909 = some suffix8910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.l.l T4_6.r.r T5_5.l.l ([4610811878397318938] ++ tail) = some tail from by
      intro tail
      rfl) suffix8910
  | decide +kernel

theorem ok_root_1_6_5_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.l.l T4_6.r.r T5_5.l.r suffix8910 = some suffix8911 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.l.l T4_6.r.r T5_5.l.r ([4610297346474791822] ++ tail) = some tail from by
      intro tail
      rfl) suffix8911
  | decide +kernel

theorem ok_root_1_6_5_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.l.r T4_6.r.l T5_5.l.l suffix8911 = some suffix8944 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.l.r T4_6.r.l T5_5.l.l ([0, 767, 767, 767, 767, 623, 623, 767, 767, 767, 767, 767, 767, 623, 623, 767, 767, 4610705612400032514, 767, 767, 767, 623, 623, 711, 767, 4503032499672194278, 767, 4458075874243124374, 767, 623, 623, 767, 767] ++ tail) = some tail from by
      intro tail
      rfl) suffix8944
  | decide +kernel

theorem ok_root_1_6_5_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.l.r T4_6.r.l T5_5.l.r suffix8944 = some suffix8977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.l.r T4_6.r.l T5_5.l.r ([0, 767, 767, 767, 767, 623, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 623, 767, 767, 767, 767, 767, 767, 767, 623, 767, 767, 767] ++ tail) = some tail from by
      intro tail
      rfl) suffix8977
  | decide +kernel

theorem ok_root_1_6_5_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.l.r T4_6.r.r T5_5.l.l suffix8977 = some suffix8999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.l.r T4_6.r.r T5_5.l.l ([0, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 4610890656510909026, 767, 767, 767, 767, 767, 767, 767, 767] ++ tail) = some tail from by
      intro tail
      rfl) suffix8999
  | decide +kernel

theorem ok_root_1_6_5_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.l.r T4_6.r.r T5_5.l.r suffix8999 = some suffix9000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.l.r T4_6.r.r T5_5.l.r ([4349665531249205254] ++ tail) = some tail from by
      intro tail
      rfl) suffix9000
  | decide +kernel

theorem ok_root_1_6_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_3.l T2_0.r T3_1.l T4_6.r T5_5.l suffix8643 = some suffix9000 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_0.r T3_1.l T4_6.r T5_5.l suffix8644 = some suffix9000
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8839)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8749)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8648)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8646)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8645)
            · exact ok_root_1_6_5_b10_b0
            · exact ok_root_1_6_5_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8647)
            · exact ok_root_1_6_5_b10_b2
            · exact ok_root_1_6_5_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8712)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8681)
            · exact ok_root_1_6_5_b10_b4
            · exact ok_root_1_6_5_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8737)
            · exact ok_root_1_6_5_b10_b6
            · exact ok_root_1_6_5_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8753)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8751)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8750)
            · exact ok_root_1_6_5_b10_b8
            · exact ok_root_1_6_5_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8752)
            · exact ok_root_1_6_5_b10_b10
            · exact ok_root_1_6_5_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8818)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8786)
            · exact ok_root_1_6_5_b10_b12
            · exact ok_root_1_6_5_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8819)
            · exact ok_root_1_6_5_b10_b14
            · exact ok_root_1_6_5_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8907)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8842)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8841)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8840)
            · exact ok_root_1_6_5_b10_b16
            · exact ok_root_1_6_5_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8842)
            · exact ok_root_1_6_5_b10_b18
            · exact ok_root_1_6_5_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8905)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8875)
            · exact ok_root_1_6_5_b10_b20
            · exact ok_root_1_6_5_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8906)
            · exact ok_root_1_6_5_b10_b22
            · exact ok_root_1_6_5_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8911)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8908)
            · exact ok_root_1_6_5_b10_b24
            · exact ok_root_1_6_5_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8910)
            · exact ok_root_1_6_5_b10_b26
            · exact ok_root_1_6_5_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8977)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8944)
            · exact ok_root_1_6_5_b10_b28
            · exact ok_root_1_6_5_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8999)
            · exact ok_root_1_6_5_b10_b30
            · exact ok_root_1_6_5_b10_b31

theorem ok_root_1_6_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_3.l T2_0.r T3_1.l T4_6.r T5_5.r suffix9000 = some suffix9010 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_3.l T2_0.r T3_1.l T4_6.r T5_5.r ([0, 3879052527989358598, 1, 4572992966714540038, 3870880965410832390, 3645146994040717318, 1, 4609610732455379654, 4122906065020862470, 3636808314427318278] ++ tail) = some tail from by
      intro tail
      rfl) suffix9010
  | decide +kernel

theorem ok_root_1_6_5_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.r.l T4_6.l.l T5_5.l.l suffix9011 = some suffix9044 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.r.l T4_6.l.l T5_5.l.l ([0, 623, 623, 311, 623, 623, 623, 311, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 311, 623, 623, 391, 623, 623, 623, 623, 623, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix9044
  | decide +kernel

theorem ok_root_1_6_5_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.r.l T4_6.l.l T5_5.l.r suffix9044 = some suffix9072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.r.l T4_6.l.l T5_5.l.r ([0, 623, 623, 3098694285586358862, 623, 623, 623, 623, 623, 623, 623, 1711375490137559678, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix9072
  | decide +kernel

theorem ok_root_1_6_5_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.r.l T4_6.l.r T5_5.l.l suffix9072 = some suffix9105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.r.l T4_6.l.r T5_5.l.l ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 623, 311, 311, 311, 311, 311, 311, 311, 623, 311, 311, 311, 311, 311, 311, 623, 623, 311, 623, 311, 623, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix9105
  | decide +kernel

theorem ok_root_1_6_5_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.r.l T4_6.l.r T5_5.l.r suffix9105 = some suffix9138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.r.l T4_6.l.r T5_5.l.r ([0, 623, 767, 623, 767, 623, 1972584418924302622, 311, 767, 623, 767, 623, 767, 623, 1693361302098350422, 623, 767, 623, 623, 623, 767, 623, 623, 311, 767, 623, 623, 623, 623, 623, 623, 623, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix9138
  | decide +kernel

theorem ok_root_1_6_5_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.r.r T4_6.l.l T5_5.l.l suffix9138 = some suffix9169 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.r.r T4_6.l.l T5_5.l.l ([0, 623, 623, 311, 623, 5994148410275530, 311, 5585379536975178, 623, 623, 623, 623, 6389800470247394, 623, 6038163218331290, 623, 623, 311, 623, 623, 623, 311, 623, 623, 623, 623, 623, 623, 623, 623, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix9169
  | decide +kernel

theorem ok_root_1_6_5_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.r.r T4_6.l.l T5_5.l.r suffix9169 = some suffix9170 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.r.r T4_6.l.l T5_5.l.r ([382937229846115706] ++ tail) = some tail from by
      intro tail
      rfl) suffix9170
  | decide +kernel

theorem ok_root_1_6_5_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.r.r T4_6.l.r T5_5.l.l suffix9170 = some suffix9203 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.r.r T4_6.l.r T5_5.l.l ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix9203
  | decide +kernel

theorem ok_root_1_6_5_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.r.r T4_6.l.r T5_5.l.r suffix9203 = some suffix9227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.r.r T4_6.l.r T5_5.l.r ([0, 446085060332859966, 311, 311, 623, 5, 311, 536227421683159422, 5638199044781314, 311, 623, 860196169521697030, 311, 833183513904648198, 104392030238462886, 311, 623, 623, 311, 491270590238290254, 623, 113320064748262294, 311, 167477609435657022] ++ tail) = some tail from by
      intro tail
      rfl) suffix9227
  | decide +kernel

theorem ok_root_1_6_5_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.r.l T4_6.l.l T5_5.l.l suffix9227 = some suffix9260 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.r.l T4_6.l.l T5_5.l.l ([0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix9260
  | decide +kernel

theorem ok_root_1_6_5_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.r.l T4_6.l.l T5_5.l.r suffix9260 = some suffix9284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.r.l T4_6.l.l T5_5.l.r ([0, 623, 623, 1435, 623, 623, 5, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 1435, 623, 623, 623, 623, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix9284
  | decide +kernel

theorem ok_root_1_6_5_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.r.l T4_6.l.r T5_5.l.l suffix9284 = some suffix9317 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.r.l T4_6.l.r T5_5.l.l ([0, 623, 623, 623, 623, 623, 623, 311, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 311, 623, 623, 623, 623, 623, 623, 623, 623, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix9317
  | decide +kernel

theorem ok_root_1_6_5_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.r.l T4_6.l.r T5_5.l.r suffix9317 = some suffix9350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.r.l T4_6.l.r T5_5.l.r ([0, 623, 767, 623, 767, 623, 767, 623, 767, 623, 767, 767, 767, 623, 1435, 767, 767, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 767, 623, 623, 623, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix9350
  | decide +kernel

theorem ok_root_1_6_5_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.r.r T4_6.l.l T5_5.l.l suffix9350 = some suffix9373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.r.r T4_6.l.l T5_5.l.l ([0, 623, 623, 623, 623, 6803121967003834, 6407444187502522, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix9373
  | decide +kernel

theorem ok_root_1_6_5_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.r.r T4_6.l.l T5_5.l.r suffix9373 = some suffix9383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.r.r T4_6.l.l T5_5.l.r ([0, 623, 623, 623, 623, 623, 623, 623, 1435, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix9383
  | decide +kernel

theorem ok_root_1_6_5_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.r.r T4_6.l.r T5_5.l.l suffix9383 = some suffix9416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.r.r T4_6.l.r T5_5.l.l ([0, 623, 623, 311, 311, 6891099989031066, 6504226888292242, 311, 311, 623, 623, 7594606127626986, 7119780841830762, 7163692679641490, 6811969574451362, 7260458183784842, 6917548355680402, 623, 623, 311, 311, 623, 623, 311, 311, 623, 623, 623, 623, 623, 623, 7234044210420074, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix9416
  | decide +kernel

theorem ok_root_1_6_5_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.r.r T4_6.l.r T5_5.l.r suffix9416 = some suffix9436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.r.r T4_6.l.r T5_5.l.r ([0, 623, 767, 767, 5, 1435, 767, 623, 623, 623, 623, 623, 623, 5, 623, 623, 623, 767, 623, 6548224541652826] ++ tail) = some tail from by
      intro tail
      rfl) suffix9436
  | decide +kernel

theorem ok_root_1_6_5_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.r.l T4_6.l.l T5_5.l.l suffix9436 = some suffix9469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.r.l T4_6.l.l T5_5.l.l ([0, 391, 391, 391, 391, 391, 391, 623, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391] ++ tail) = some tail from by
      intro tail
      rfl) suffix9469
  | decide +kernel

theorem ok_root_1_6_5_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.r.l T4_6.l.l T5_5.l.r suffix9469 = some suffix9502 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.r.l T4_6.l.l T5_5.l.r ([0, 391, 391, 391, 391, 391, 623, 391, 623, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391] ++ tail) = some tail from by
      intro tail
      rfl) suffix9502
  | decide +kernel

theorem ok_root_1_6_5_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.r.l T4_6.l.r T5_5.l.l suffix9502 = some suffix9535 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.r.l T4_6.l.r T5_5.l.l ([0, 623, 391, 311, 623, 311, 623, 311, 311, 391, 391, 623, 623, 623, 391, 311, 311, 391, 391, 623, 391, 391, 391, 311, 623, 391, 391, 391, 391, 391, 391, 623, 391] ++ tail) = some tail from by
      intro tail
      rfl) suffix9535
  | decide +kernel

theorem ok_root_1_6_5_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.r.l T4_6.l.r T5_5.l.r suffix9535 = some suffix9568 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.r.l T4_6.l.r T5_5.l.r ([0, 391, 623, 623, 623, 623, 623, 623, 623, 391, 391, 623, 623, 391, 391, 623, 623, 391, 391, 391, 391, 391, 391, 391, 623, 391, 391, 391, 391, 391, 391, 391, 391] ++ tail) = some tail from by
      intro tail
      rfl) suffix9568
  | decide +kernel

theorem ok_root_1_6_5_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.r.r T4_6.l.l T5_5.l.l suffix9568 = some suffix9601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.r.r T4_6.l.l T5_5.l.l ([0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 391, 623, 391, 623, 623, 623, 623, 391, 391, 391, 391, 623, 623, 623, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix9601
  | decide +kernel

theorem ok_root_1_6_5_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.r.r T4_6.l.l T5_5.l.r suffix9601 = some suffix9630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.r.r T4_6.l.l T5_5.l.r ([0, 623, 734095199549870670, 623, 623, 5242383843112034, 623, 623, 623, 623, 623, 623, 623, 5224851836974054, 391, 499908182169088446, 391, 391, 5435820504634490, 623, 176176945745097414, 391, 391, 391, 391, 623, 5347851076760698, 623, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix9630
  | decide +kernel

theorem ok_root_1_6_5_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.r.r T4_6.l.r T5_5.l.l suffix9630 = some suffix9663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.r.r T4_6.l.r T5_5.l.l ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 623, 311, 311, 311, 623, 311, 311, 623, 623, 311, 311, 623, 623, 311, 311, 623, 391, 311, 623, 623, 623, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix9663
  | decide +kernel

theorem ok_root_1_6_5_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.r.r T4_6.l.r T5_5.l.r suffix9663 = some suffix9696 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.r.r T4_6.l.r T5_5.l.r ([0, 623, 623, 311, 833350588073701382, 623, 320274541643256438, 311, 383421693424505350, 623, 623, 623, 623, 623, 623, 311, 113504782626255646, 391, 623, 623, 623, 623, 257338496027439710, 623, 329475254894162406, 391, 391, 391, 391, 623, 623, 623, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix9696
  | decide +kernel

theorem ok_root_1_6_5_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.r.l T4_6.l.l T5_5.l.l suffix9696 = some suffix9729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.r.l T4_6.l.l T5_5.l.l ([0, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 623, 391, 623, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391] ++ tail) = some tail from by
      intro tail
      rfl) suffix9729
  | decide +kernel

theorem ok_root_1_6_5_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.r.l T4_6.l.l T5_5.l.r suffix9729 = some suffix9762 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.r.l T4_6.l.l T5_5.l.r ([0, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391] ++ tail) = some tail from by
      intro tail
      rfl) suffix9762
  | decide +kernel

theorem ok_root_1_6_5_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.r.l T4_6.l.r T5_5.l.l suffix9762 = some suffix9795 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.r.l T4_6.l.r T5_5.l.l ([0, 391, 391, 623, 623, 623, 391, 623, 623, 623, 391, 623, 623, 623, 391, 623, 623, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 623, 391] ++ tail) = some tail from by
      intro tail
      rfl) suffix9795
  | decide +kernel

theorem ok_root_1_6_5_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.r.l T4_6.l.r T5_5.l.r suffix9795 = some suffix9828 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.r.l T4_6.l.r T5_5.l.r ([0, 391, 391, 391, 623, 391, 391, 623, 623, 391, 391, 623, 623, 391, 391, 623, 623, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391] ++ tail) = some tail from by
      intro tail
      rfl) suffix9828
  | decide +kernel

theorem ok_root_1_6_5_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.r.r T4_6.l.l T5_5.l.l suffix9828 = some suffix9861 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.r.r T4_6.l.l T5_5.l.l ([0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 391, 391, 391, 391, 623, 623, 623, 623, 623, 391, 391, 391, 623, 623, 623, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix9861
  | decide +kernel

theorem ok_root_1_6_5_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.r.r T4_6.l.l T5_5.l.r suffix9861 = some suffix9890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.r.r T4_6.l.l T5_5.l.r ([0, 623, 623, 391, 623, 623, 623, 623, 623, 5659674082473578, 623, 623, 623, 5, 391, 391, 391, 391, 623, 5730274670990770, 391, 391, 391, 391, 391, 391, 623, 391, 391] ++ tail) = some tail from by
      intro tail
      rfl) suffix9890
  | decide +kernel

theorem ok_root_1_6_5_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.r.r T4_6.l.r T5_5.l.l suffix9890 = some suffix9923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.r.r T4_6.l.r T5_5.l.l ([0, 623, 623, 311, 623, 623, 623, 311, 311, 623, 623, 623, 623, 623, 623, 623, 623, 391, 391, 623, 391, 623, 623, 623, 623, 623, 391, 623, 391, 623, 623, 623, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix9923
  | decide +kernel

theorem ok_root_1_6_5_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.r.r T4_6.l.r T5_5.l.r suffix9923 = some suffix9956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.r.r T4_6.l.r T5_5.l.r ([0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 391, 391, 391, 391, 391, 391, 623, 623, 391, 391, 391, 391, 391, 391, 623, 391] ++ tail) = some tail from by
      intro tail
      rfl) suffix9956
  | decide +kernel

theorem ok_root_1_6_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_3.l T2_0.r T3_1.r T4_6.l T5_5.l suffix9010 = some suffix9956 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_0.r T3_1.r T4_6.l T5_5.l suffix9011 = some suffix9956
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9436)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9227)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9138)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9072)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9044)
            · exact ok_root_1_6_5_b12_b0
            · exact ok_root_1_6_5_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9105)
            · exact ok_root_1_6_5_b12_b2
            · exact ok_root_1_6_5_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9170)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9169)
            · exact ok_root_1_6_5_b12_b4
            · exact ok_root_1_6_5_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9203)
            · exact ok_root_1_6_5_b12_b6
            · exact ok_root_1_6_5_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9350)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9284)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9260)
            · exact ok_root_1_6_5_b12_b8
            · exact ok_root_1_6_5_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9317)
            · exact ok_root_1_6_5_b12_b10
            · exact ok_root_1_6_5_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9383)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9373)
            · exact ok_root_1_6_5_b12_b12
            · exact ok_root_1_6_5_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9416)
            · exact ok_root_1_6_5_b12_b14
            · exact ok_root_1_6_5_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9696)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9568)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9502)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9469)
            · exact ok_root_1_6_5_b12_b16
            · exact ok_root_1_6_5_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9535)
            · exact ok_root_1_6_5_b12_b18
            · exact ok_root_1_6_5_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9630)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9601)
            · exact ok_root_1_6_5_b12_b20
            · exact ok_root_1_6_5_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9663)
            · exact ok_root_1_6_5_b12_b22
            · exact ok_root_1_6_5_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9828)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9762)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9729)
            · exact ok_root_1_6_5_b12_b24
            · exact ok_root_1_6_5_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9795)
            · exact ok_root_1_6_5_b12_b26
            · exact ok_root_1_6_5_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9890)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9861)
            · exact ok_root_1_6_5_b12_b28
            · exact ok_root_1_6_5_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9923)
            · exact ok_root_1_6_5_b12_b30
            · exact ok_root_1_6_5_b12_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_00
