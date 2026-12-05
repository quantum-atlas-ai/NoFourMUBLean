import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_03.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_1_4_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.l.r T4_1.r.l T5_4.r.r suffix1745 = some suffix1776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.l.r T4_1.r.l T5_4.r.r ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix1776
  | decide +kernel

theorem ok_root_4_1_4_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.l.r T4_1.r.r T5_4.r.l suffix1776 = some suffix1809 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.l.r T4_1.r.r T5_4.r.l ([0, 27, 27, 9, 9, 4580904086958688382, 27, 4609339601969436986, 2938875099356006586, 27, 27, 3539395274902822510, 27, 27, 27, 4609690844788955514, 27, 27, 27, 51, 51, 27, 27, 51, 51, 27, 27, 51, 27, 27, 27, 51, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix1809
  | decide +kernel

theorem ok_root_4_1_4_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.l.r T4_1.r.r T5_4.r.r suffix1809 = some suffix1836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.l.r T4_1.r.r T5_4.r.r ([0, 27, 9, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix1836
  | decide +kernel

theorem ok_root_4_1_4_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.l.l T4_1.r.l T5_4.r.l suffix1836 = some suffix1837 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.l.l T4_1.r.l T5_4.r.l ([2895372479420243342] ++ tail) = some tail from by
      intro tail
      rfl) suffix1837
  | decide +kernel

theorem ok_root_4_1_4_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.l.l T4_1.r.l T5_4.r.r suffix1837 = some suffix1870 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.l.l T4_1.r.l T5_4.r.r ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix1870
  | decide +kernel

theorem ok_root_4_1_4_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.l.l T4_1.r.r T5_4.r.l suffix1870 = some suffix1871 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.l.l T4_1.r.r T5_4.r.l ([2877138041146703150] ++ tail) = some tail from by
      intro tail
      rfl) suffix1871
  | decide +kernel

theorem ok_root_4_1_4_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.l.l T4_1.r.r T5_4.r.r suffix1871 = some suffix1872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.l.l T4_1.r.r T5_4.r.r ([2372541789742042134] ++ tail) = some tail from by
      intro tail
      rfl) suffix1872
  | decide +kernel

theorem ok_root_4_1_4_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.l.r T4_1.r.l T5_4.r.l suffix1872 = some suffix1902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.l.r T4_1.r.l T5_4.r.l ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix1902
  | decide +kernel

theorem ok_root_4_1_4_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.l.r T4_1.r.l T5_4.r.r suffix1902 = some suffix1934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.l.r T4_1.r.l T5_4.r.r ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix1934
  | decide +kernel

theorem ok_root_4_1_4_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.l.r T4_1.r.r T5_4.r.l suffix1934 = some suffix1964 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.l.r T4_1.r.r T5_4.r.l ([0, 27, 27, 21, 27, 27, 27, 21, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix1964
  | decide +kernel

theorem ok_root_4_1_4_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.l.r T4_1.r.r T5_4.r.r suffix1964 = some suffix1997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.l.r T4_1.r.r T5_4.r.r ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix1997
  | decide +kernel

theorem ok_root_4_1_4_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.l.l T4_1.r.l T5_4.r.l suffix1997 = some suffix2030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.l.l T4_1.r.l T5_4.r.l ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 51, 27, 51, 51, 27, 27, 51, 27, 27, 27, 51, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix2030
  | decide +kernel

theorem ok_root_4_1_4_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.l.l T4_1.r.l T5_4.r.r suffix2030 = some suffix2063 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.l.l T4_1.r.l T5_4.r.r ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 1143050501536074926, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix2063
  | decide +kernel

theorem ok_root_4_1_4_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.l.l T4_1.r.r T5_4.r.l suffix2063 = some suffix2096 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.l.l T4_1.r.r T5_4.r.l ([0, 51, 51, 51, 9, 51, 27, 51, 51, 51, 27, 9, 9, 27, 27, 51, 27, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 27, 51, 51] ++ tail) = some tail from by
      intro tail
      rfl) suffix2096
  | decide +kernel

theorem ok_root_4_1_4_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.l.l T4_1.r.r T5_4.r.r suffix2096 = some suffix2128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.l.l T4_1.r.r T5_4.r.r ([0, 27, 9, 9, 27, 27, 51, 9, 27, 27, 9, 903, 27, 27, 27, 27, 1453904154062818542, 903, 9, 9, 27, 27, 51, 9, 27, 27, 9, 903, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix2128
  | decide +kernel

theorem ok_root_4_1_4_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.l.r T4_1.r.l T5_4.r.l suffix2128 = some suffix2161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.l.r T4_1.r.l T5_4.r.l ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 51, 27, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix2161
  | decide +kernel

theorem ok_root_4_1_4_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.l.r T4_1.r.l T5_4.r.r suffix2161 = some suffix2194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.l.r T4_1.r.l T5_4.r.r ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix2194
  | decide +kernel

theorem ok_root_4_1_4_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.l.r T4_1.r.r T5_4.r.l suffix2194 = some suffix2227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.l.r T4_1.r.r T5_4.r.l ([0, 27, 27, 51, 51, 51, 27, 51, 51, 27, 27, 51, 27, 27, 27, 51, 27, 51, 27, 51, 51, 51, 27, 51, 51, 27, 27, 51, 27, 27, 27, 51, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix2227
  | decide +kernel

theorem ok_root_4_1_4_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.l.r T4_1.r.r T5_4.r.r suffix2227 = some suffix2260 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.l.r T4_1.r.r T5_4.r.r ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 51, 51, 27, 27, 51, 27, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix2260
  | decide +kernel

theorem ok_root_4_1_4_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.l.l T4_1.r.l T5_4.r.l suffix2260 = some suffix2293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.l.l T4_1.r.l T5_4.r.l ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 3039926153734848462, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix2293
  | decide +kernel

theorem ok_root_4_1_4_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.l.l T4_1.r.l T5_4.r.r suffix2293 = some suffix2326 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.l.l T4_1.r.l T5_4.r.r ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix2326
  | decide +kernel

theorem ok_root_4_1_4_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.l.l T4_1.r.r T5_4.r.l suffix2326 = some suffix2359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.l.l T4_1.r.r T5_4.r.l ([0, 27, 27, 9, 9, 27, 27, 51, 27, 2976875879068229574, 27, 2940776721895186310, 2562246088569548454, 27, 27, 3566847009547927526, 27, 2679506542655422286, 27, 2670446558252723998, 2300940707777908302, 27, 27, 51, 27, 3021911720815402958, 27, 3003897279297642446, 2607352290378641134, 27, 27, 3629870801437917182, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix2359
  | decide +kernel

theorem ok_root_4_1_4_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.l.l T4_1.r.r T5_4.r.r suffix2359 = some suffix2392 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.l.l T4_1.r.r T5_4.r.r ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 903, 903, 27, 27, 27, 27, 27, 27, 903, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix2392
  | decide +kernel

theorem ok_root_4_1_4_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.l.r T4_1.r.l T5_4.r.l suffix2392 = some suffix2425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.l.r T4_1.r.l T5_4.r.l ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix2425
  | decide +kernel

theorem ok_root_4_1_4_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.l.r T4_1.r.l T5_4.r.r suffix2425 = some suffix2458 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.l.r T4_1.r.l T5_4.r.r ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix2458
  | decide +kernel

theorem ok_root_4_1_4_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.l.r T4_1.r.r T5_4.r.l suffix2458 = some suffix2491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.l.r T4_1.r.r T5_4.r.l ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 51, 27, 27, 27, 51, 27, 27, 27, 51, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix2491
  | decide +kernel

theorem ok_root_4_1_4_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.l.r T4_1.r.r T5_4.r.r suffix2491 = some suffix2524 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.l.r T4_1.r.r T5_4.r.r ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix2524
  | decide +kernel

theorem ok_root_4_1_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_4.r.v) T1_10.l T2_3.l T3_4.l T4_1.r T5_4.r suffix1606 = some suffix2524 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.l T2_3.l T3_4.l T4_1.r T5_4.r suffix1607 = some suffix2524
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1997)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1836)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1712)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1672)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1640)
            · exact ok_root_4_1_4_b3_b0
            · exact ok_root_4_1_4_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1698)
            · exact ok_root_4_1_4_b3_b2
            · exact ok_root_4_1_4_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1745)
            · exact ok_root_4_1_4_b3_b4
            · exact ok_root_4_1_4_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1809)
            · exact ok_root_4_1_4_b3_b6
            · exact ok_root_4_1_4_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1872)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1870)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1837)
            · exact ok_root_4_1_4_b3_b8
            · exact ok_root_4_1_4_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1871)
            · exact ok_root_4_1_4_b3_b10
            · exact ok_root_4_1_4_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1934)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1902)
            · exact ok_root_4_1_4_b3_b12
            · exact ok_root_4_1_4_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1964)
            · exact ok_root_4_1_4_b3_b14
            · exact ok_root_4_1_4_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2260)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2128)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2063)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2030)
            · exact ok_root_4_1_4_b3_b16
            · exact ok_root_4_1_4_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2096)
            · exact ok_root_4_1_4_b3_b18
            · exact ok_root_4_1_4_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2194)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2161)
            · exact ok_root_4_1_4_b3_b20
            · exact ok_root_4_1_4_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2227)
            · exact ok_root_4_1_4_b3_b22
            · exact ok_root_4_1_4_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2392)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2326)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2293)
            · exact ok_root_4_1_4_b3_b24
            · exact ok_root_4_1_4_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2359)
            · exact ok_root_4_1_4_b3_b26
            · exact ok_root_4_1_4_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2458)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2425)
            · exact ok_root_4_1_4_b3_b28
            · exact ok_root_4_1_4_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2491)
            · exact ok_root_4_1_4_b3_b30
            · exact ok_root_4_1_4_b3_b31

theorem ok_root_4_1_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_4.l.v) T1_10.l T2_3.l T3_4.r T4_1.l T5_4.l suffix2524 = some suffix2529 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_4.l.v) T1_10.l T2_3.l T3_4.r T4_1.l T5_4.l ([0, 4041631461873292994, 5, 4113354521323771690, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2529
  | decide +kernel

theorem ok_root_4_1_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_4.r.v) T1_10.l T2_3.l T3_4.r T4_1.l T5_4.r suffix2529 = some suffix2647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_4.r.v) T1_10.l T2_3.l T3_4.r T4_1.l T5_4.r ([0, 3537528233975092378, 4059418179963720558, 2784970592520298790, 4078038602452309314, 4213095004572225558, 2024389742623200630, 0, 583, 583, 583, 583, 583, 0, 1083, 1083, 51, 27, 1083, 1083, 1083, 27, 27, 27, 5, 27, 1083, 1083, 51, 51, 1083, 1083, 1083, 1083, 1083, 1083, 51, 27, 1083, 1083, 1083, 1083, 0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 1083, 583, 27, 27, 1083, 1083, 1083, 27, 27, 27, 27, 1083, 583, 27, 27, 3778888290612191606, 2873849865440387078, 5, 3510533300034736414, 0, 27, 27, 27, 27, 27, 5, 27, 27, 27, 5, 5, 27, 27, 27, 27, 27, 0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 583, 583, 27, 27, 27, 27, 27, 27, 583, 27, 27, 27, 4418953187831517606, 3590352806744588294] ++ tail) = some tail from by
      intro tail
      rfl) suffix2647
  | decide +kernel

theorem ok_root_4_1_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.r.v).add T5_4.l.v) T1_10.l T2_3.l T3_4.r T4_1.r T5_4.l suffix2647 = some suffix2656 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.r.v).add T5_4.l.v) T1_10.l T2_3.l T3_4.r T4_1.r T5_4.l ([0, 4608442823056889402, 4607980839136573026, 4384001275189008138, 4608767668445853410, 4607954228118550202, 4607408672766596810, 4563836985134815090, 4608415395635296082] ++ tail) = some tail from by
      intro tail
      rfl) suffix2656
  | decide +kernel

theorem ok_root_4_1_4_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.r.l T4_1.r.l T5_4.r.l suffix2657 = some suffix2658 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.r.l T4_1.r.l T5_4.r.l ([3617630747420665282] ++ tail) = some tail from by
      intro tail
      rfl) suffix2658
  | decide +kernel

theorem ok_root_4_1_4_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.r.l T4_1.r.l T5_4.r.r suffix2658 = some suffix2667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.r.l T4_1.r.l T5_4.r.r ([0, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix2667
  | decide +kernel

theorem ok_root_4_1_4_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.r.l T4_1.r.r T5_4.r.l suffix2667 = some suffix2668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.r.l T4_1.r.r T5_4.r.l ([4504070215173178998] ++ tail) = some tail from by
      intro tail
      rfl) suffix2668
  | decide +kernel

theorem ok_root_4_1_4_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.r.l T4_1.r.r T5_4.r.r suffix2668 = some suffix2678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.r.l T4_1.r.r T5_4.r.r ([0, 27, 27, 27, 2188757853386453062, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix2678
  | decide +kernel

theorem ok_root_4_1_4_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.r.r T4_1.r.l T5_4.r.l suffix2678 = some suffix2678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.r.r T4_1.r.l T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2678
  | decide +kernel

theorem ok_root_4_1_4_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.r.r T4_1.r.l T5_4.r.r suffix2678 = some suffix2678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.r.r T4_1.r.l T5_4.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2678
  | decide +kernel

theorem ok_root_4_1_4_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.r.r T4_1.r.r T5_4.r.l suffix2678 = some suffix2678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.r.r T4_1.r.r T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2678
  | decide +kernel

theorem ok_root_4_1_4_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.r.r T4_1.r.r T5_4.r.r suffix2678 = some suffix2678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.r.r T4_1.r.r T5_4.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2678
  | decide +kernel

theorem ok_root_4_1_4_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.r.l T4_1.r.l T5_4.r.l suffix2678 = some suffix2679 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.r.l T4_1.r.l T5_4.r.l ([4609032281363911778] ++ tail) = some tail from by
      intro tail
      rfl) suffix2679
  | decide +kernel

theorem ok_root_4_1_4_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.r.l T4_1.r.l T5_4.r.r suffix2679 = some suffix2680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.r.l T4_1.r.l T5_4.r.r ([4383730189688483846] ++ tail) = some tail from by
      intro tail
      rfl) suffix2680
  | decide +kernel

theorem ok_root_4_1_4_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.r.l T4_1.r.r T5_4.r.l suffix2680 = some suffix2691 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.r.l T4_1.r.r T5_4.r.l ([0, 27, 27, 27, 21, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix2691
  | decide +kernel

theorem ok_root_4_1_4_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.r.l T4_1.r.r T5_4.r.r suffix2691 = some suffix2692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.r.l T4_1.r.r T5_4.r.r ([4424012574464516894] ++ tail) = some tail from by
      intro tail
      rfl) suffix2692
  | decide +kernel

theorem ok_root_4_1_4_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.r.r T4_1.r.l T5_4.r.l suffix2692 = some suffix2692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.r.r T4_1.r.l T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2692
  | decide +kernel

theorem ok_root_4_1_4_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.r.r T4_1.r.l T5_4.r.r suffix2692 = some suffix2692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.r.r T4_1.r.l T5_4.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2692
  | decide +kernel

theorem ok_root_4_1_4_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.r.r T4_1.r.r T5_4.r.l suffix2692 = some suffix2692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.r.r T4_1.r.r T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2692
  | decide +kernel

theorem ok_root_4_1_4_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.r.r T4_1.r.r T5_4.r.r suffix2692 = some suffix2693 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.r.r T4_1.r.r T5_4.r.r ([3887185658524835846] ++ tail) = some tail from by
      intro tail
      rfl) suffix2693
  | decide +kernel

theorem ok_root_4_1_4_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.r.l T4_1.r.l T5_4.r.l suffix2693 = some suffix2726 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.r.l T4_1.r.l T5_4.r.l ([0, 27, 27, 51, 27, 51, 51, 51, 51, 27, 27, 27, 27, 51, 27, 51, 27, 51, 27, 51, 27, 51, 51, 51, 51, 27, 27, 27, 27, 51, 27, 51, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix2726
  | decide +kernel

theorem ok_root_4_1_4_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.r.l T4_1.r.l T5_4.r.r suffix2726 = some suffix2757 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.r.l T4_1.r.l T5_4.r.r ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 51, 1083, 51, 27, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix2757
  | decide +kernel

theorem ok_root_4_1_4_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.r.l T4_1.r.r T5_4.r.l suffix2757 = some suffix2789 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.r.l T4_1.r.r T5_4.r.l ([0, 51, 27, 51, 51, 51, 51, 51, 27, 27, 51, 27, 51, 27, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 27, 51, 27, 51, 27, 51, 51] ++ tail) = some tail from by
      intro tail
      rfl) suffix2789
  | decide +kernel

theorem ok_root_4_1_4_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.r.l T4_1.r.r T5_4.r.r suffix2789 = some suffix2821 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.r.l T4_1.r.r T5_4.r.r ([0, 27, 27, 51, 27, 51, 27, 51, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 51, 51, 51, 51, 51, 51, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix2821
  | decide +kernel

theorem ok_root_4_1_4_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.r.r T4_1.r.l T5_4.r.l suffix2821 = some suffix2822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.r.r T4_1.r.l T5_4.r.l ([3751505821022462462] ++ tail) = some tail from by
      intro tail
      rfl) suffix2822
  | decide +kernel

theorem ok_root_4_1_4_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.r.r T4_1.r.l T5_4.r.r suffix2822 = some suffix2823 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.r.r T4_1.r.l T5_4.r.r ([3053483539810353158] ++ tail) = some tail from by
      intro tail
      rfl) suffix2823
  | decide +kernel

theorem ok_root_4_1_4_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.r.r T4_1.r.r T5_4.r.l suffix2823 = some suffix2824 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.r.r T4_1.r.r T5_4.r.l ([3562354404434674486] ++ tail) = some tail from by
      intro tail
      rfl) suffix2824
  | decide +kernel

theorem ok_root_4_1_4_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.r.r T4_1.r.r T5_4.r.r suffix2824 = some suffix2825 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.r.r T4_1.r.r T5_4.r.r ([3053448050244108678] ++ tail) = some tail from by
      intro tail
      rfl) suffix2825
  | decide +kernel

theorem ok_root_4_1_4_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.r.l T4_1.r.l T5_4.r.l suffix2825 = some suffix2856 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.r.l T4_1.r.l T5_4.r.l ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 51, 27, 51, 27, 27, 27, 27, 27, 5, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix2856
  | decide +kernel

theorem ok_root_4_1_4_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.r.l T4_1.r.l T5_4.r.r suffix2856 = some suffix2889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.r.l T4_1.r.l T5_4.r.r ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix2889
  | decide +kernel

theorem ok_root_4_1_4_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.r.l T4_1.r.r T5_4.r.l suffix2889 = some suffix2920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.r.l T4_1.r.r T5_4.r.l ([0, 27, 27, 51, 27, 51, 27, 51, 27, 27, 27, 27, 27, 27, 27, 27, 27, 51, 27, 51, 27, 51, 27, 27, 27, 51, 27, 51, 27, 51, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix2920
  | decide +kernel

theorem ok_root_4_1_4_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.r.l T4_1.r.r T5_4.r.r suffix2920 = some suffix2953 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.r.l T4_1.r.r T5_4.r.r ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix2953
  | decide +kernel

theorem ok_root_4_1_4_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.r.r T4_1.r.l T5_4.r.l suffix2953 = some suffix2954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.r.r T4_1.r.l T5_4.r.l ([4373468410425647566] ++ tail) = some tail from by
      intro tail
      rfl) suffix2954
  | decide +kernel

theorem ok_root_4_1_4_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.r.r T4_1.r.l T5_4.r.r suffix2954 = some suffix2955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.r.r T4_1.r.l T5_4.r.r ([3688992047950995462] ++ tail) = some tail from by
      intro tail
      rfl) suffix2955
  | decide +kernel

theorem ok_root_4_1_4_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.r.r T4_1.r.r T5_4.r.l suffix2955 = some suffix2956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.r.r T4_1.r.r T5_4.r.l ([4337017254913229318] ++ tail) = some tail from by
      intro tail
      rfl) suffix2956
  | decide +kernel

theorem ok_root_4_1_4_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.r.r T4_1.r.r T5_4.r.r suffix2956 = some suffix2957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.r.r T4_1.r.r T5_4.r.r ([3805610529089748998] ++ tail) = some tail from by
      intro tail
      rfl) suffix2957
  | decide +kernel

theorem ok_root_4_1_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.r.v).add T5_4.r.v) T1_10.l T2_3.l T3_4.r T4_1.r T5_4.r suffix2656 = some suffix2957 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.l T2_3.l T3_4.r T4_1.r T5_4.r suffix2657 = some suffix2957
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2693)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2678)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2678)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2667)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2658)
            · exact ok_root_4_1_4_b7_b0
            · exact ok_root_4_1_4_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2668)
            · exact ok_root_4_1_4_b7_b2
            · exact ok_root_4_1_4_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2678)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2678)
            · exact ok_root_4_1_4_b7_b4
            · exact ok_root_4_1_4_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2678)
            · exact ok_root_4_1_4_b7_b6
            · exact ok_root_4_1_4_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2692)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2680)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2679)
            · exact ok_root_4_1_4_b7_b8
            · exact ok_root_4_1_4_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2691)
            · exact ok_root_4_1_4_b7_b10
            · exact ok_root_4_1_4_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2692)
            · exact ok_root_4_1_4_b7_b12
            · exact ok_root_4_1_4_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2692)
            · exact ok_root_4_1_4_b7_b14
            · exact ok_root_4_1_4_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2825)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2821)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2757)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2726)
            · exact ok_root_4_1_4_b7_b16
            · exact ok_root_4_1_4_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2789)
            · exact ok_root_4_1_4_b7_b18
            · exact ok_root_4_1_4_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2823)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2822)
            · exact ok_root_4_1_4_b7_b20
            · exact ok_root_4_1_4_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2824)
            · exact ok_root_4_1_4_b7_b22
            · exact ok_root_4_1_4_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2953)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2889)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2856)
            · exact ok_root_4_1_4_b7_b24
            · exact ok_root_4_1_4_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2920)
            · exact ok_root_4_1_4_b7_b26
            · exact ok_root_4_1_4_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2955)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2954)
            · exact ok_root_4_1_4_b7_b28
            · exact ok_root_4_1_4_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2956)
            · exact ok_root_4_1_4_b7_b30
            · exact ok_root_4_1_4_b7_b31

theorem ok_root_4_1_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_4.l.v) T1_10.l T2_3.r T3_4.l T4_1.l T5_4.l suffix2957 = some suffix2958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_4.l.v) T1_10.l T2_3.r T3_4.l T4_1.l T5_4.l ([3002513438455896834] ++ tail) = some tail from by
      intro tail
      rfl) suffix2958
  | decide +kernel

theorem ok_root_4_1_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_4.r.v) T1_10.l T2_3.r T3_4.l T4_1.l T5_4.r suffix2958 = some suffix2990 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_4.r.v) T1_10.l T2_3.r T3_4.l T4_1.l T5_4.r ([0, 3246573897268600014, 2922649404399877422, 5, 3583931072057972866, 2805573217647861158, 3282672650832321918, 2868790531687882310, 5, 3345116966569384138, 3691677989537323514, 0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 3871975880540559546] ++ tail) = some tail from by
      intro tail
      rfl) suffix2990
  | decide +kernel

theorem ok_root_4_1_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.r.v).add T5_4.l.v) T1_10.l T2_3.r T3_4.l T4_1.r T5_4.l suffix2990 = some suffix2993 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.r.v).add T5_4.l.v) T1_10.l T2_3.r T3_4.l T4_1.r T5_4.l ([0, 3988739084955687626, 4421040183344896874] ++ tail) = some tail from by
      intro tail
      rfl) suffix2993
  | decide +kernel

theorem ok_root_4_1_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.r.v).add T5_4.r.v) T1_10.l T2_3.r T3_4.l T4_1.r T5_4.r suffix2993 = some suffix3166 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.r.v).add T5_4.r.v) T1_10.l T2_3.r T3_4.l T4_1.r T5_4.r ([0, 3409002318610308566, 2868403735523663054, 3426998935703903750, 2832190091702619262, 3898940500824037826, 3908357233150269650, 4313346140956269130, 0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 3436094181788269854, 4466767629784193194, 3485633322850197158, 0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 3012904719112175598, 1219, 2985883095544700878, 27, 27, 27, 27, 27, 3665926458880262022, 0, 27, 27, 2535189383742656134, 27, 27, 27, 27, 27, 2895723318118940510, 27, 2544170254847856230, 27, 27, 27, 27, 27, 27, 2580295594141683406, 903, 27, 27, 27, 27, 2967868662642032574, 2598318857463557862, 2958817474323980166, 903, 27, 27, 27, 27, 4024961619040672346, 0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 4556377076290034442, 0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 3584862082526354926, 3629897833760800286, 4196313900595026146, 4475373658457512554, 4610679825315780890] ++ tail) = some tail from by
      intro tail
      rfl) suffix3166
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_03
