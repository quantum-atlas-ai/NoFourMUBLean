import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_11.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_5_0_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.l.r T4_5.r.l T5_0.r.r suffix1661 = some suffix1692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.l.r T4_5.r.l T5_0.r.r ([0, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 379, 607, 607, 607, 607, 607, 607, 379, 379, 607, 607, 607, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix1692
  | decide +kernel

theorem ok_root_4_5_0_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.l.r T4_5.r.r T5_0.r.l suffix1692 = some suffix1725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.l.r T4_5.r.r T5_0.r.l ([0, 1439, 1439, 17, 1439, 1439, 1439, 1439, 1439, 607, 607, 1170941082652990854, 17, 1439, 607, 1226870815643924498, 4157017548279247886, 1439, 607, 1439, 1439, 1439, 1439, 1439, 1439, 607, 607, 851185388993437086, 3260612558070703326, 607, 607, 3130808059253748602, 1439] ++ tail) = some tail from by
      intro tail
      rfl) suffix1725
  | decide +kernel

theorem ok_root_4_5_0_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.l.r T4_5.r.r T5_0.r.r suffix1725 = some suffix1752 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.l.r T4_5.r.r T5_0.r.r ([0, 1439, 1439, 1439, 607, 607, 17, 17, 607, 607, 1439, 379, 379, 1439, 379, 1439, 1439, 1439, 1439, 379, 379, 379, 379, 607, 607, 1439, 1439] ++ tail) = some tail from by
      intro tail
      rfl) suffix1752
  | decide +kernel

theorem ok_root_4_5_0_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.r.l T5_0.r.l suffix1752 = some suffix1783 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.r.l T5_0.r.l ([0, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 379, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix1783
  | decide +kernel

theorem ok_root_4_5_0_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.r.l T5_0.r.r suffix1783 = some suffix1816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.r.l T5_0.r.r ([0, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 379, 379, 379, 379, 607, 379, 379, 379, 607, 607, 379, 379, 607, 607, 607, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix1816
  | decide +kernel

theorem ok_root_4_5_0_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.r.r T5_0.r.l suffix1816 = some suffix1817 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.r.r T5_0.r.l ([1801445455367228758] ++ tail) = some tail from by
      intro tail
      rfl) suffix1817
  | decide +kernel

theorem ok_root_4_5_0_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.r.r T5_0.r.r suffix1817 = some suffix1843 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.r.r T5_0.r.r ([0, 607, 607, 607, 17, 607, 607, 607, 607, 607, 17, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix1843
  | decide +kernel

theorem ok_root_4_5_0_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.r.l T5_0.r.l suffix1843 = some suffix1873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.r.l T5_0.r.l ([0, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix1873
  | decide +kernel

theorem ok_root_4_5_0_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.r.l T5_0.r.r suffix1873 = some suffix1905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.r.l T5_0.r.r ([0, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 379, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix1905
  | decide +kernel

theorem ok_root_4_5_0_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.r.r T5_0.r.l suffix1905 = some suffix1935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.r.r T5_0.r.l ([0, 607, 607, 5, 1369099612168416766, 607, 607, 5, 3477418009604126166, 607, 607, 607, 607, 5, 607, 607, 311122225421688398, 607, 607, 607, 5, 607, 607, 607, 607, 607, 607, 607, 5, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix1935
  | decide +kernel

theorem ok_root_4_5_0_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.r.r T5_0.r.r suffix1935 = some suffix1968 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.r.r T5_0.r.r ([0, 607, 607, 607, 17, 607, 607, 4179478388496397814, 4602685211161466502, 607, 607, 607, 607, 607, 607, 607, 607, 379, 379, 379, 379, 607, 607, 607, 607, 607, 379, 607, 379, 607, 607, 607, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix1968
  | decide +kernel

theorem ok_root_4_5_0_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.r.l T5_0.r.l suffix1968 = some suffix2001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.r.l T5_0.r.l ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix2001
  | decide +kernel

theorem ok_root_4_5_0_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.r.l T5_0.r.r suffix2001 = some suffix2034 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.r.l T5_0.r.r ([0, 291, 379, 291, 379, 291, 291, 291, 291, 291, 379, 291, 379, 291, 379, 291, 379, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix2034
  | decide +kernel

theorem ok_root_4_5_0_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.r.r T5_0.r.l suffix2034 = some suffix2067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.r.r T5_0.r.l ([0, 291, 291, 17, 379, 291, 291, 291, 291, 291, 291, 17, 379, 291, 291, 1261013646338076198, 379, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix2067
  | decide +kernel

theorem ok_root_4_5_0_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.r.r T5_0.r.r suffix2067 = some suffix2099 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.r.r T5_0.r.r ([0, 291, 379, 379, 291, 379, 379, 379, 379, 379, 379, 379, 291, 379, 379, 379, 291, 291, 291, 379, 291, 291, 291, 291, 291, 291, 291, 379, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix2099
  | decide +kernel

theorem ok_root_4_5_0_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.r.l T5_0.r.l suffix2099 = some suffix2132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.r.l T5_0.r.l ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix2132
  | decide +kernel

theorem ok_root_4_5_0_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.r.l T5_0.r.r suffix2132 = some suffix2165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.r.l T5_0.r.r ([0, 291, 291, 291, 291, 291, 607, 291, 291, 291, 379, 291, 291, 291, 607, 291, 379, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix2165
  | decide +kernel

theorem ok_root_4_5_0_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.r.r T5_0.r.l suffix2165 = some suffix2198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.r.r T5_0.r.l ([0, 291, 291, 291, 291, 291, 291, 1439, 291, 291, 291, 563086928517758310, 291, 291, 291, 1439, 1439, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix2198
  | decide +kernel

theorem ok_root_4_5_0_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.r.r T5_0.r.r suffix2198 = some suffix2231 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.r.r T5_0.r.r ([0, 291, 291, 291, 379, 291, 379, 1439, 379, 291, 379, 379, 379, 291, 379, 379, 379, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix2231
  | decide +kernel

theorem ok_root_4_5_0_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.r.l T5_0.r.l suffix2231 = some suffix2264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.r.l T5_0.r.l ([0, 607, 379, 607, 379, 291, 291, 291, 291, 607, 607, 607, 379, 607, 607, 607, 607, 291, 291, 291, 291, 291, 291, 291, 291, 607, 607, 607, 379, 607, 607, 607, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix2264
  | decide +kernel

theorem ok_root_4_5_0_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.r.l T5_0.r.r suffix2264 = some suffix2297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.r.l T5_0.r.r ([0, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 607, 379, 379, 379, 291, 379, 291, 379, 291, 291, 291, 291, 379, 379, 379, 379, 379, 379, 379, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix2297
  | decide +kernel

theorem ok_root_4_5_0_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.r.r T5_0.r.l suffix2297 = some suffix2330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.r.r T5_0.r.l ([0, 607, 379, 17, 379, 607, 379, 770120784695594790, 379, 607, 379, 824164057524817822, 379, 607, 379, 607, 379, 291, 291, 1040337170199867158, 379, 291, 291, 291, 291, 607, 379, 635056819322654670, 379, 607, 379, 212061081071476582, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix2330
  | decide +kernel

theorem ok_root_4_5_0_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.r.r T5_0.r.r suffix2330 = some suffix2363 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.r.r T5_0.r.r ([0, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 291, 379, 379, 379, 291, 291, 291, 379, 379, 379, 379, 379, 379, 379, 379, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix2363
  | decide +kernel

theorem ok_root_4_5_0_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.r.l T5_0.r.l suffix2363 = some suffix2396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.r.l T5_0.r.l ([0, 291, 291, 291, 291, 607, 607, 607, 291, 607, 607, 607, 607, 607, 607, 607, 607, 291, 291, 291, 291, 291, 291, 291, 291, 607, 291, 291, 291, 607, 607, 607, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix2396
  | decide +kernel

theorem ok_root_4_5_0_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.r.l T5_0.r.r suffix2396 = some suffix2429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.r.l T5_0.r.r ([0, 607, 379, 291, 379, 607, 607, 607, 379, 607, 607, 379, 379, 607, 607, 607, 607, 291, 291, 291, 291, 291, 291, 291, 291, 419, 379, 291, 379, 419, 419, 291, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix2429
  | decide +kernel

theorem ok_root_4_5_0_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.r.r T5_0.r.l suffix2429 = some suffix2462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.r.r T5_0.r.l ([0, 607, 291, 607, 379, 607, 607, 826771788288489410, 607, 607, 607, 607, 607, 607, 607, 607, 607, 291, 291, 291, 291, 291, 291, 291, 291, 607, 291, 607, 379, 607, 291, 607, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix2462
  | decide +kernel

theorem ok_root_4_5_0_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.r.r T5_0.r.r suffix2462 = some suffix2495 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.r.r T5_0.r.r ([0, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 607, 379, 379, 379, 291, 291, 291, 291, 291, 291, 291, 291, 291, 379, 379, 379, 291, 379, 379, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix2495
  | decide +kernel

theorem ok_root_4_5_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_0.r.v) T1_2.l T2_11.l T3_4.l T4_5.r T5_0.r suffix1522 = some suffix2495 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.l T2_11.l T3_4.l T4_5.r T5_0.r suffix1523 = some suffix2495
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1968)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1752)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1628)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1588)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1556)
            · exact ok_root_4_5_0_b3_b0
            · exact ok_root_4_5_0_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1614)
            · exact ok_root_4_5_0_b3_b2
            · exact ok_root_4_5_0_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1661)
            · exact ok_root_4_5_0_b3_b4
            · exact ok_root_4_5_0_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1725)
            · exact ok_root_4_5_0_b3_b6
            · exact ok_root_4_5_0_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1843)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1816)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1783)
            · exact ok_root_4_5_0_b3_b8
            · exact ok_root_4_5_0_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1817)
            · exact ok_root_4_5_0_b3_b10
            · exact ok_root_4_5_0_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1905)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1873)
            · exact ok_root_4_5_0_b3_b12
            · exact ok_root_4_5_0_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1935)
            · exact ok_root_4_5_0_b3_b14
            · exact ok_root_4_5_0_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2231)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2099)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2034)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2001)
            · exact ok_root_4_5_0_b3_b16
            · exact ok_root_4_5_0_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2067)
            · exact ok_root_4_5_0_b3_b18
            · exact ok_root_4_5_0_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2165)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2132)
            · exact ok_root_4_5_0_b3_b20
            · exact ok_root_4_5_0_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2198)
            · exact ok_root_4_5_0_b3_b22
            · exact ok_root_4_5_0_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2363)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2297)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2264)
            · exact ok_root_4_5_0_b3_b24
            · exact ok_root_4_5_0_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2330)
            · exact ok_root_4_5_0_b3_b26
            · exact ok_root_4_5_0_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2396)
            · exact ok_root_4_5_0_b3_b28
            · exact ok_root_4_5_0_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2462)
            · exact ok_root_4_5_0_b3_b30
            · exact ok_root_4_5_0_b3_b31

theorem ok_root_4_5_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_0.l.v) T1_2.l T2_11.l T3_4.r T4_5.l T5_0.l suffix2495 = some suffix2500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_0.l.v) T1_2.l T2_11.l T3_4.r T4_5.l T5_0.l ([0, 2588426299889628930, 13, 2408594576147518978, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2500
  | decide +kernel

theorem ok_root_4_5_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_0.r.v) T1_2.l T2_11.l T3_4.r T4_5.l T5_0.r suffix2500 = some suffix2621 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_0.r.v) T1_2.l T2_11.l T3_4.r T4_5.l T5_0.r ([0, 3417180989840328890, 0, 13, 3494790476528452478, 1439, 607, 607, 607, 607, 0, 607, 2660483893591898234, 3728351575541581970, 3408508042145474538, 4611128519438612434, 0, 2580558966798095326, 3427236619649057574, 4609830105003988006, 607, 2580559735412568638, 3021913082691125718, 607, 607, 607, 607, 13, 2661624631599784638, 2517508692357829518, 4610243877651785222, 291, 291, 2598574039491396270, 3066949010295562814, 2544531007171777022, 2985884337278853526, 13, 607, 291, 291, 13, 2679638952858477342, 2211264196785877734, 2616588704112640638, 0, 4386302206506263222, 607, 21, 607, 419, 607, 607, 607, 21, 4431461485521113622, 419, 291, 4610814694390051494, 3611885243442438606, 3512806154761576742, 21, 419, 419, 291, 419, 3166028339335201446, 419, 3093970865573233158, 3629873476868538782, 3120991467257848430, 3629899109342806630, 13, 3611425111391005010, 0, 607, 607, 607, 607, 607, 607, 419, 607, 607, 13, 13, 607, 419, 607, 607, 607, 0, 419, 419, 607, 419, 607, 607, 419, 419, 607, 419, 607, 419, 419, 419, 419, 419, 419, 607, 419, 419, 419, 419, 419, 419, 419, 419, 419, 2706659584381326434, 3148013219154199578] ++ tail) = some tail from by
      intro tail
      rfl) suffix2621
  | decide +kernel

theorem ok_root_4_5_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_0.l.v) T1_2.l T2_11.l T3_4.r T4_5.r T5_0.l suffix2621 = some suffix2630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_0.l.v) T1_2.l T2_11.l T3_4.r T4_5.r T5_0.l ([0, 2417610605696381846, 2183068231378399614, 2011939159391524586, 1768701331616298170, 2102701988679512630, 1886187194075312174, 1670021829504153058, 1462716333765424070] ++ tail) = some tail from by
      intro tail
      rfl) suffix2630
  | decide +kernel

theorem ok_root_4_5_0_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.r.l T4_5.r.l T5_0.r.l suffix2631 = some suffix2646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.r.l T4_5.r.l T5_0.r.l ([0, 1439, 1439, 607, 1439, 607, 1439, 607, 1439, 1439, 607, 607, 607, 607, 1439] ++ tail) = some tail from by
      intro tail
      rfl) suffix2646
  | decide +kernel

theorem ok_root_4_5_0_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.r.l T4_5.r.l T5_0.r.r suffix2646 = some suffix2655 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.r.l T4_5.r.l T5_0.r.r ([0, 607, 607, 1439, 607, 607, 607, 607, 1439] ++ tail) = some tail from by
      intro tail
      rfl) suffix2655
  | decide +kernel

theorem ok_root_4_5_0_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.r.l T4_5.r.r T5_0.r.l suffix2655 = some suffix2666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.r.l T4_5.r.r T5_0.r.l ([0, 1439, 1439, 1439, 1439, 1439, 1439, 607, 1439, 1439, 1439] ++ tail) = some tail from by
      intro tail
      rfl) suffix2666
  | decide +kernel

theorem ok_root_4_5_0_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.r.l T4_5.r.r T5_0.r.r suffix2666 = some suffix2676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.r.l T4_5.r.r T5_0.r.r ([0, 1439, 1439, 1439, 1439, 607, 607, 1439, 1439, 1439] ++ tail) = some tail from by
      intro tail
      rfl) suffix2676
  | decide +kernel

theorem ok_root_4_5_0_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.r.r T4_5.r.l T5_0.r.l suffix2676 = some suffix2676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.r.r T4_5.r.l T5_0.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2676
  | decide +kernel

theorem ok_root_4_5_0_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.r.r T4_5.r.l T5_0.r.r suffix2676 = some suffix2676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.r.r T4_5.r.l T5_0.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2676
  | decide +kernel

theorem ok_root_4_5_0_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.r.r T4_5.r.r T5_0.r.l suffix2676 = some suffix2676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.r.r T4_5.r.r T5_0.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2676
  | decide +kernel

theorem ok_root_4_5_0_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.r.r T4_5.r.r T5_0.r.r suffix2676 = some suffix2676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.r.r T4_5.r.r T5_0.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2676
  | decide +kernel

theorem ok_root_4_5_0_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.r.l T4_5.r.l T5_0.r.l suffix2676 = some suffix2686 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.r.l T4_5.r.l T5_0.r.l ([0, 607, 607, 607, 607, 607, 607, 607, 607, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix2686
  | decide +kernel

theorem ok_root_4_5_0_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.r.l T4_5.r.l T5_0.r.r suffix2686 = some suffix2699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.r.l T4_5.r.l T5_0.r.r ([0, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix2699
  | decide +kernel

theorem ok_root_4_5_0_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.r.l T4_5.r.r T5_0.r.l suffix2699 = some suffix2710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.r.l T4_5.r.r T5_0.r.l ([0, 607, 607, 607, 5, 3491487313098175526, 2202257401014915566, 2166228732861821246, 607, 607, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix2710
  | decide +kernel

theorem ok_root_4_5_0_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.r.l T4_5.r.r T5_0.r.r suffix2710 = some suffix2730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.r.l T4_5.r.r T5_0.r.r ([0, 607, 4508737947025011894, 607, 607, 607, 607, 607, 607, 607, 1439, 3030920917273976910, 607, 607, 607, 607, 607, 607, 2184243191332991454, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix2730
  | decide +kernel

theorem ok_root_4_5_0_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.r.r T4_5.r.l T5_0.r.l suffix2730 = some suffix2730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.r.r T4_5.r.l T5_0.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2730
  | decide +kernel

theorem ok_root_4_5_0_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.r.r T4_5.r.l T5_0.r.r suffix2730 = some suffix2730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.r.r T4_5.r.l T5_0.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2730
  | decide +kernel

theorem ok_root_4_5_0_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.r.r T4_5.r.r T5_0.r.l suffix2730 = some suffix2730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.r.r T4_5.r.r T5_0.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2730
  | decide +kernel

theorem ok_root_4_5_0_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.r.r T4_5.r.r T5_0.r.r suffix2730 = some suffix2731 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.r.r T4_5.r.r T5_0.r.r ([3012888385279062062] ++ tail) = some tail from by
      intro tail
      rfl) suffix2731
  | decide +kernel

theorem ok_root_4_5_0_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.r.l T4_5.r.l T5_0.r.l suffix2731 = some suffix2764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.r.l T4_5.r.l T5_0.r.l ([0, 291, 291, 291, 291, 1439, 1439, 1439, 1439, 607, 607, 607, 291, 2220271499061179006, 607, 1439, 1439, 291, 291, 291, 291, 2490487966270607702, 291, 291, 291, 291, 291, 291, 291, 2175235580155589182, 2562545654621540822, 2139206954935357846, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix2764
  | decide +kernel

theorem ok_root_4_5_0_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.r.l T4_5.r.l T5_0.r.r suffix2764 = some suffix2795 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.r.l T4_5.r.l T5_0.r.r ([0, 607, 607, 291, 1439, 1439, 1439, 607, 607, 607, 607, 607, 607, 607, 607, 291, 291, 291, 291, 1439, 3926997291475779718, 291, 1439, 291, 291, 291, 291, 607, 607, 291, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix2795
  | decide +kernel

theorem ok_root_4_5_0_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.r.l T4_5.r.r T5_0.r.l suffix2795 = some suffix2827 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.r.l T4_5.r.r T5_0.r.l ([0, 1439, 291, 1439, 1439, 1439, 1439, 1439, 1439, 607, 1439, 1439, 1439, 1439, 2103178372648120430, 1439, 291, 291, 291, 291, 1439, 291, 1, 1439, 291, 291, 291, 291, 2103178312543654118, 291, 1, 1439] ++ tail) = some tail from by
      intro tail
      rfl) suffix2827
  | decide +kernel

theorem ok_root_4_5_0_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.r.l T4_5.r.r T5_0.r.r suffix2827 = some suffix2859 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.r.l T4_5.r.r T5_0.r.r ([0, 1439, 1439, 1439, 1439, 1439, 1439, 1439, 607, 607, 1439, 1439, 1439, 1439, 1439, 1439, 291, 291, 291, 291, 291, 1439, 1439, 1439, 291, 291, 291, 291, 291, 1439, 1439, 1439] ++ tail) = some tail from by
      intro tail
      rfl) suffix2859
  | decide +kernel

theorem ok_root_4_5_0_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.r.r T4_5.r.l T5_0.r.l suffix2859 = some suffix2860 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.r.r T4_5.r.l T5_0.r.l ([2922824888847798278] ++ tail) = some tail from by
      intro tail
      rfl) suffix2860
  | decide +kernel

theorem ok_root_4_5_0_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.r.r T4_5.r.l T5_0.r.r suffix2860 = some suffix2861 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.r.r T4_5.r.l T5_0.r.r ([3427237607172947974] ++ tail) = some tail from by
      intro tail
      rfl) suffix2861
  | decide +kernel

theorem ok_root_4_5_0_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.r.r T4_5.r.r T5_0.r.l suffix2861 = some suffix2862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.r.r T4_5.r.r T5_0.r.l ([2661080013028225030] ++ tail) = some tail from by
      intro tail
      rfl) suffix2862
  | decide +kernel

theorem ok_root_4_5_0_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.r.r T4_5.r.r T5_0.r.r suffix2862 = some suffix2863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.r.r T4_5.r.r T5_0.r.r ([3030393281078452230] ++ tail) = some tail from by
      intro tail
      rfl) suffix2863
  | decide +kernel

theorem ok_root_4_5_0_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.r.l T4_5.r.l T5_0.r.l suffix2863 = some suffix2894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.r.l T4_5.r.l T5_0.r.l ([0, 607, 607, 607, 607, 607, 607, 1868990509200724678, 607, 607, 607, 607, 607, 607, 607, 291, 291, 291, 291, 1850976007666504502, 607, 1823954594581713550, 607, 607, 607, 607, 607, 607, 607, 607, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix2894
  | decide +kernel

theorem ok_root_4_5_0_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.r.l T4_5.r.l T5_0.r.r suffix2894 = some suffix2927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.r.l T4_5.r.l T5_0.r.r ([0, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 291, 419, 291, 291, 607, 607, 607, 607, 419, 419, 607, 607, 607, 419, 607, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix2927
  | decide +kernel

theorem ok_root_4_5_0_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.r.l T4_5.r.r T5_0.r.l suffix2927 = some suffix2958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.r.l T4_5.r.r T5_0.r.l ([0, 607, 607, 1372952401648022454, 607, 1841969078940267030, 607, 5, 1439, 607, 607, 5, 607, 607, 5, 291, 291, 1300974062649996126, 291, 1796933168616215014, 607, 1760904526220308798, 2103178518559445206, 607, 607, 5, 607, 1499660078238659318, 607, 5, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix2958
  | decide +kernel

theorem ok_root_4_5_0_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.r.l T4_5.r.r T5_0.r.r suffix2958 = some suffix2991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.r.l T4_5.r.r T5_0.r.r ([0, 607, 607, 607, 607, 607, 607, 1439, 607, 607, 607, 607, 607, 607, 607, 607, 607, 291, 291, 291, 291, 607, 607, 607, 607, 607, 379, 607, 379, 607, 607, 607, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix2991
  | decide +kernel

theorem ok_root_4_5_0_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.r.r T4_5.r.l T5_0.r.l suffix2991 = some suffix2992 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.r.r T4_5.r.l T5_0.r.l ([2526516239178109478] ++ tail) = some tail from by
      intro tail
      rfl) suffix2992
  | decide +kernel

theorem ok_root_4_5_0_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.r.r T4_5.r.l T5_0.r.r suffix2992 = some suffix2993 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.r.r T4_5.r.l T5_0.r.r ([2967869749447303686] ++ tail) = some tail from by
      intro tail
      rfl) suffix2993
  | decide +kernel

theorem ok_root_4_5_0_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.r.r T4_5.r.r T5_0.r.l suffix2993 = some suffix2994 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.r.r T4_5.r.r T5_0.r.l ([2364325681270747142] ++ tail) = some tail from by
      intro tail
      rfl) suffix2994
  | decide +kernel

theorem ok_root_4_5_0_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.r.r T4_5.r.r T5_0.r.r suffix2994 = some suffix2995 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.r.r T4_5.r.r T5_0.r.r ([2787655868147191814] ++ tail) = some tail from by
      intro tail
      rfl) suffix2995
  | decide +kernel

theorem ok_root_4_5_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_0.r.v) T1_2.l T2_11.l T3_4.r T4_5.r T5_0.r suffix2630 = some suffix2995 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.l T2_11.l T3_4.r T4_5.r T5_0.r suffix2631 = some suffix2995
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2731)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2676)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2676)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2655)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2646)
            · exact ok_root_4_5_0_b7_b0
            · exact ok_root_4_5_0_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2666)
            · exact ok_root_4_5_0_b7_b2
            · exact ok_root_4_5_0_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2676)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2676)
            · exact ok_root_4_5_0_b7_b4
            · exact ok_root_4_5_0_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2676)
            · exact ok_root_4_5_0_b7_b6
            · exact ok_root_4_5_0_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2730)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2699)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2686)
            · exact ok_root_4_5_0_b7_b8
            · exact ok_root_4_5_0_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2710)
            · exact ok_root_4_5_0_b7_b10
            · exact ok_root_4_5_0_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2730)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2730)
            · exact ok_root_4_5_0_b7_b12
            · exact ok_root_4_5_0_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2730)
            · exact ok_root_4_5_0_b7_b14
            · exact ok_root_4_5_0_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2863)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2859)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2795)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2764)
            · exact ok_root_4_5_0_b7_b16
            · exact ok_root_4_5_0_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2827)
            · exact ok_root_4_5_0_b7_b18
            · exact ok_root_4_5_0_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2861)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2860)
            · exact ok_root_4_5_0_b7_b20
            · exact ok_root_4_5_0_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2862)
            · exact ok_root_4_5_0_b7_b22
            · exact ok_root_4_5_0_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2991)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2927)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2894)
            · exact ok_root_4_5_0_b7_b24
            · exact ok_root_4_5_0_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2958)
            · exact ok_root_4_5_0_b7_b26
            · exact ok_root_4_5_0_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2993)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2992)
            · exact ok_root_4_5_0_b7_b28
            · exact ok_root_4_5_0_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2994)
            · exact ok_root_4_5_0_b7_b30
            · exact ok_root_4_5_0_b7_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_11
