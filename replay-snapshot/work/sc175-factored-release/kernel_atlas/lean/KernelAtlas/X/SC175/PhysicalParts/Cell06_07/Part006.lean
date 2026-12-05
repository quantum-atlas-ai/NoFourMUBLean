import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_07.Part005

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_9_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_9.l.v) T1_6.l T2_7.r T3_4.r T4_9.r T5_9.l suffix7626 = some suffix7755 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_9.l.v) T1_6.l T2_7.r T3_4.r T4_9.r T5_9.l ([0, 1873505877570071074, 2341968560163276938, 17, 1801906041246468570, 0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 0, 231, 231, 231, 231, 231, 231, 231, 231, 0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 2476987522604248638, 2720182151271566798, 17, 549447404410706086, 17, 0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 2332872910053625382, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix7755
  | decide +kernel

theorem ok_root_4_9_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_9.r.v) T1_6.l T2_7.r T3_4.r T4_9.r T5_9.r suffix7755 = some suffix7758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_9.r.v) T1_6.l T2_7.r T3_4.r T4_9.r T5_9.r ([0, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix7758
  | decide +kernel

theorem ok_root_4_9_9_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.l.l T5_9.l.l suffix7759 = some suffix7760 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.l.l T5_9.l.l ([2597398316046935038] ++ tail) = some tail from by
      intro tail
      rfl) suffix7760
  | decide +kernel

theorem ok_root_4_9_9_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.l.l T5_9.l.r suffix7760 = some suffix7761 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.l.l T5_9.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix7761
  | decide +kernel

theorem ok_root_4_9_9_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.l.r T5_9.l.l suffix7761 = some suffix7762 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.l.r T5_9.l.l ([2750771392225878390] ++ tail) = some tail from by
      intro tail
      rfl) suffix7762
  | decide +kernel

theorem ok_root_4_9_9_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.l.r T5_9.l.r suffix7762 = some suffix7763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.l.r T5_9.l.r ([3002625525344617150] ++ tail) = some tail from by
      intro tail
      rfl) suffix7763
  | decide +kernel

theorem ok_root_4_9_9_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.l.l T5_9.l.l suffix7763 = some suffix7764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.l.l T5_9.l.l ([2812700284347729882] ++ tail) = some tail from by
      intro tail
      rfl) suffix7764
  | decide +kernel

theorem ok_root_4_9_9_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.l.l T5_9.l.r suffix7764 = some suffix7765 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.l.l T5_9.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix7765
  | decide +kernel

theorem ok_root_4_9_9_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.l.r T5_9.l.l suffix7765 = some suffix7798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.l.r T5_9.l.l ([0, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 231, 1047, 231, 231, 231, 231, 231, 231, 1047, 1167, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 251, 1047, 1047, 1047, 251, 1047] ++ tail) = some tail from by
      intro tail
      rfl) suffix7798
  | decide +kernel

theorem ok_root_4_9_9_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.l.r T5_9.l.r suffix7798 = some suffix7799 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.l.r T5_9.l.r ([3289967495480489610] ++ tail) = some tail from by
      intro tail
      rfl) suffix7799
  | decide +kernel

theorem ok_root_4_9_9_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.l.l T5_9.l.l suffix7799 = some suffix7812 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.l.l T5_9.l.l ([0, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167] ++ tail) = some tail from by
      intro tail
      rfl) suffix7812
  | decide +kernel

theorem ok_root_4_9_9_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.l.l T5_9.l.r suffix7812 = some suffix7813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.l.l T5_9.l.r ([2606423107575817086] ++ tail) = some tail from by
      intro tail
      rfl) suffix7813
  | decide +kernel

theorem ok_root_4_9_9_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.l.r T5_9.l.l suffix7813 = some suffix7846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.l.r T5_9.l.l ([0, 1167, 1167, 1167, 2561832173101850630, 231, 1167, 231, 231, 1167, 9, 775, 775, 231, 231, 231, 231, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 775, 775, 1167, 1167, 1167, 1167] ++ tail) = some tail from by
      intro tail
      rfl) suffix7846
  | decide +kernel

theorem ok_root_4_9_9_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.l.r T5_9.l.r suffix7846 = some suffix7847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.l.r T5_9.l.r ([2732818566510190766] ++ tail) = some tail from by
      intro tail
      rfl) suffix7847
  | decide +kernel

theorem ok_root_4_9_9_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.l.l T5_9.l.l suffix7847 = some suffix7868 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.l.l T5_9.l.l ([0, 1167, 1047, 1167, 1047, 1047, 1167, 1167, 231, 1167, 1167, 1167, 1167, 1167, 1047, 1167, 1167, 1167, 1167, 1167, 1167] ++ tail) = some tail from by
      intro tail
      rfl) suffix7868
  | decide +kernel

theorem ok_root_4_9_9_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.l.l T5_9.l.r suffix7868 = some suffix7869 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.l.l T5_9.l.r ([2884511587873347578] ++ tail) = some tail from by
      intro tail
      rfl) suffix7869
  | decide +kernel

theorem ok_root_4_9_9_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.l.r T5_9.l.l suffix7869 = some suffix7902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.l.r T5_9.l.l ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 1047, 1167, 231, 231, 251, 1047, 231, 231, 1167, 1167, 231, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix7902
  | decide +kernel

theorem ok_root_4_9_9_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.l.r T5_9.l.r suffix7902 = some suffix7925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.l.r T5_9.l.r ([0, 1167, 231, 231, 231, 231, 231, 231, 231, 231, 231, 1167, 1167, 1167, 1167, 231, 1167, 1167, 231, 1167, 1167, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix7925
  | decide +kernel

theorem ok_root_4_9_9_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.l.l T5_9.l.l suffix7925 = some suffix7926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.l.l T5_9.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix7926
  | decide +kernel

theorem ok_root_4_9_9_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.l.l T5_9.l.r suffix7926 = some suffix7926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.l.l T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7926
  | decide +kernel

theorem ok_root_4_9_9_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.l.r T5_9.l.l suffix7926 = some suffix7927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.l.r T5_9.l.l ([2813571098068280370] ++ tail) = some tail from by
      intro tail
      rfl) suffix7927
  | decide +kernel

theorem ok_root_4_9_9_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.l.r T5_9.l.r suffix7927 = some suffix7928 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.l.r T5_9.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix7928
  | decide +kernel

theorem ok_root_4_9_9_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.l.l T5_9.l.l suffix7928 = some suffix7929 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.l.l T5_9.l.l ([2848755469511297298] ++ tail) = some tail from by
      intro tail
      rfl) suffix7929
  | decide +kernel

theorem ok_root_4_9_9_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.l.l T5_9.l.r suffix7929 = some suffix7930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.l.l T5_9.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix7930
  | decide +kernel

theorem ok_root_4_9_9_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.l.r T5_9.l.l suffix7930 = some suffix7957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.l.r T5_9.l.l ([0, 1167, 1047, 1167, 1047, 1167, 1047, 1167, 1047, 1167, 251, 1167, 1047, 1167, 251, 1047, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 251, 1167] ++ tail) = some tail from by
      intro tail
      rfl) suffix7957
  | decide +kernel

theorem ok_root_4_9_9_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.l.r T5_9.l.r suffix7957 = some suffix7958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.l.r T5_9.l.r ([3244957887368177658] ++ tail) = some tail from by
      intro tail
      rfl) suffix7958
  | decide +kernel

theorem ok_root_4_9_9_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.l.l T5_9.l.l suffix7958 = some suffix7959 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.l.l T5_9.l.l ([2246377030119925042] ++ tail) = some tail from by
      intro tail
      rfl) suffix7959
  | decide +kernel

theorem ok_root_4_9_9_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.l.l T5_9.l.r suffix7959 = some suffix7960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.l.l T5_9.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix7960
  | decide +kernel

theorem ok_root_4_9_9_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.l.r T5_9.l.l suffix7960 = some suffix7992 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.l.r T5_9.l.l ([0, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167] ++ tail) = some tail from by
      intro tail
      rfl) suffix7992
  | decide +kernel

theorem ok_root_4_9_9_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.l.r T5_9.l.r suffix7992 = some suffix7993 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.l.r T5_9.l.r ([2804590287184864222] ++ tail) = some tail from by
      intro tail
      rfl) suffix7993
  | decide +kernel

theorem ok_root_4_9_9_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.l.l T5_9.l.l suffix7993 = some suffix8017 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.l.l T5_9.l.l ([0, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167] ++ tail) = some tail from by
      intro tail
      rfl) suffix8017
  | decide +kernel

theorem ok_root_4_9_9_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.l.l T5_9.l.r suffix8017 = some suffix8018 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.l.l T5_9.l.r ([2920654733958695218] ++ tail) = some tail from by
      intro tail
      rfl) suffix8018
  | decide +kernel

theorem ok_root_4_9_9_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.l.r T5_9.l.l suffix8018 = some suffix8051 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.l.r T5_9.l.l ([0, 1167, 1167, 251, 1167, 251, 1167, 251, 1047, 1167, 1167, 251, 1167, 251, 1167, 251, 251, 1167, 1167, 251, 1167, 1167, 1167, 251, 1167, 1167, 1167, 251, 1167, 1167, 1167, 251, 1167] ++ tail) = some tail from by
      intro tail
      rfl) suffix8051
  | decide +kernel

theorem ok_root_4_9_9_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.l.r T5_9.l.r suffix8051 = some suffix8080 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.l.r T5_9.l.r ([0, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167] ++ tail) = some tail from by
      intro tail
      rfl) suffix8080
  | decide +kernel

theorem ok_root_4_9_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_9.l.v) T1_6.r T2_7.l T3_4.l T4_9.l T5_9.l suffix7758 = some suffix8080 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_7.l T3_4.l T4_9.l T5_9.l suffix7759 = some suffix8080
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7925)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7799)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7763)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7761)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7760)
            · exact ok_root_4_9_9_b16_b0
            · exact ok_root_4_9_9_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7762)
            · exact ok_root_4_9_9_b16_b2
            · exact ok_root_4_9_9_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7765)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7764)
            · exact ok_root_4_9_9_b16_b4
            · exact ok_root_4_9_9_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7798)
            · exact ok_root_4_9_9_b16_b6
            · exact ok_root_4_9_9_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7847)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7813)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7812)
            · exact ok_root_4_9_9_b16_b8
            · exact ok_root_4_9_9_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7846)
            · exact ok_root_4_9_9_b16_b10
            · exact ok_root_4_9_9_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7869)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7868)
            · exact ok_root_4_9_9_b16_b12
            · exact ok_root_4_9_9_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7902)
            · exact ok_root_4_9_9_b16_b14
            · exact ok_root_4_9_9_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7958)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7928)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7926)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7926)
            · exact ok_root_4_9_9_b16_b16
            · exact ok_root_4_9_9_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7927)
            · exact ok_root_4_9_9_b16_b18
            · exact ok_root_4_9_9_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7930)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7929)
            · exact ok_root_4_9_9_b16_b20
            · exact ok_root_4_9_9_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7957)
            · exact ok_root_4_9_9_b16_b22
            · exact ok_root_4_9_9_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7993)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7960)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7959)
            · exact ok_root_4_9_9_b16_b24
            · exact ok_root_4_9_9_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7992)
            · exact ok_root_4_9_9_b16_b26
            · exact ok_root_4_9_9_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8018)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8017)
            · exact ok_root_4_9_9_b16_b28
            · exact ok_root_4_9_9_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8051)
            · exact ok_root_4_9_9_b16_b30
            · exact ok_root_4_9_9_b16_b31

theorem ok_root_4_9_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_9.r.v) T1_6.r T2_7.l T3_4.l T4_9.l T5_9.r suffix8080 = some suffix8085 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_9.r.v) T1_6.r T2_7.l T3_4.l T4_9.l T5_9.r ([0, 2966684689398550974, 3325776390274668138, 13, 3253833145311496194] ++ tail) = some tail from by
      intro tail
      rfl) suffix8085
  | decide +kernel

theorem ok_root_4_9_9_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.r.l T5_9.l.l suffix8086 = some suffix8087 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.r.l T5_9.l.l ([2876863866668343302] ++ tail) = some tail from by
      intro tail
      rfl) suffix8087
  | decide +kernel

theorem ok_root_4_9_9_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.r.l T5_9.l.r suffix8087 = some suffix8088 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.r.l T5_9.l.r ([3200981821197217862] ++ tail) = some tail from by
      intro tail
      rfl) suffix8088
  | decide +kernel

theorem ok_root_4_9_9_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.r.r T5_9.l.l suffix8088 = some suffix8089 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.r.r T5_9.l.l ([2912695391305138182] ++ tail) = some tail from by
      intro tail
      rfl) suffix8089
  | decide +kernel

theorem ok_root_4_9_9_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.r.r T5_9.l.r suffix8089 = some suffix8090 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.r.r T5_9.l.r ([3155810129571348486] ++ tail) = some tail from by
      intro tail
      rfl) suffix8090
  | decide +kernel

theorem ok_root_4_9_9_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.r.l T5_9.l.l suffix8090 = some suffix8123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.r.l T5_9.l.l ([0, 1047, 1047, 1047, 3700208478119531142, 231, 1047, 1047, 4068711998479144378, 231, 231, 231, 231, 231, 231, 231, 231, 1047, 1167, 3673239656972063382, 3682123710798713670, 251, 1047, 251, 4023667206062011994, 251, 1167, 251, 1167, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix8123
  | decide +kernel

theorem ok_root_4_9_9_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.r.l T5_9.l.r suffix8123 = some suffix8124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.r.l T5_9.l.r ([3600733461879780618] ++ tail) = some tail from by
      intro tail
      rfl) suffix8124
  | decide +kernel

theorem ok_root_4_9_9_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.r.r T5_9.l.l suffix8124 = some suffix8157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.r.r T5_9.l.l ([0, 3808488383415865526, 3781317251919294926, 3835545294426337286, 3862434821820477686, 4356845617414853914, 4185796792647497026, 4554986408757728338, 4311897582172001458, 231, 231, 1055, 3700516496245772294, 231, 231, 1055, 4383946380108641290, 3781370028519281094, 3763214892387267254, 1527, 3853322069340361214, 4293777630370018834, 4140734408035931650, 4491892033400272258, 4275816008510952858, 251, 3682378797697700238, 1055, 3790517965354709174, 251, 4167756005791831466, 251, 4329868000115725602] ++ tail) = some tail from by
      intro tail
      rfl) suffix8157
  | decide +kernel

theorem ok_root_4_9_9_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.r.r T5_9.l.r suffix8157 = some suffix8158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.r.r T5_9.l.r ([4087139813696287406] ++ tail) = some tail from by
      intro tail
      rfl) suffix8158
  | decide +kernel

theorem ok_root_4_9_9_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.r.l T5_9.l.l suffix8158 = some suffix8191 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.r.l T5_9.l.l ([0, 775, 775, 775, 775, 231, 231, 231, 231, 231, 775, 775, 775, 231, 231, 231, 231, 775, 775, 775, 775, 251, 775, 251, 775, 775, 775, 775, 775, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix8191
  | decide +kernel

theorem ok_root_4_9_9_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.r.l T5_9.l.r suffix8191 = some suffix8221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.r.l T5_9.l.r ([0, 775, 775, 231, 3138063565289705478, 231, 3110989336971010054, 775, 775, 775, 775, 231, 2885941468880240646, 231, 775, 775, 775, 775, 775, 3228108971981213774, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix8221
  | decide +kernel

theorem ok_root_4_9_9_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.r.r T5_9.l.l suffix8221 = some suffix8254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.r.r T5_9.l.l ([0, 775, 775, 775, 775, 231, 231, 775, 775, 775, 775, 775, 775, 231, 231, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix8254
  | decide +kernel

theorem ok_root_4_9_9_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.r.r T5_9.l.r suffix8254 = some suffix8282 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.r.r T5_9.l.r ([0, 775, 775, 775, 775, 775, 775, 775, 775, 775, 231, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix8282
  | decide +kernel

theorem ok_root_4_9_9_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.r.l T5_9.l.l suffix8282 = some suffix8315 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.r.l T5_9.l.l ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix8315
  | decide +kernel

theorem ok_root_4_9_9_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.r.l T5_9.l.r suffix8315 = some suffix8348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.r.l T5_9.l.r ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 1167, 231, 3529221225877615238, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix8348
  | decide +kernel

theorem ok_root_4_9_9_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.r.r T5_9.l.l suffix8348 = some suffix8381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.r.r T5_9.l.l ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 251, 775, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix8381
  | decide +kernel

theorem ok_root_4_9_9_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.r.r T5_9.l.r suffix8381 = some suffix8414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.r.r T5_9.l.r ([0, 231, 231, 231, 3673529928176259102, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 775, 775, 775, 231, 231, 231, 4077807158655841522, 231, 231, 231, 775, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix8414
  | decide +kernel

theorem ok_root_4_9_9_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.r.l T5_9.l.l suffix8414 = some suffix8415 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.r.l T5_9.l.l ([3047991375303467494] ++ tail) = some tail from by
      intro tail
      rfl) suffix8415
  | decide +kernel

theorem ok_root_4_9_9_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.r.l T5_9.l.r suffix8415 = some suffix8416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.r.l T5_9.l.r ([3173709534500602702] ++ tail) = some tail from by
      intro tail
      rfl) suffix8416
  | decide +kernel

theorem ok_root_4_9_9_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.r.r T5_9.l.l suffix8416 = some suffix8417 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.r.r T5_9.l.l ([3237213323508932614] ++ tail) = some tail from by
      intro tail
      rfl) suffix8417
  | decide +kernel

theorem ok_root_4_9_9_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.r.r T5_9.l.r suffix8417 = some suffix8418 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.r.r T5_9.l.r ([3426095831704330510] ++ tail) = some tail from by
      intro tail
      rfl) suffix8418
  | decide +kernel

theorem ok_root_4_9_9_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.r.l T5_9.l.l suffix8418 = some suffix8451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.r.l T5_9.l.l ([0, 1167, 1167, 3655163685735863150, 3664047739570918406, 251, 1167, 251, 3987638409001039594, 251, 1167, 251, 1167, 251, 1047, 251, 251, 1167, 1167, 3637078918389879874, 13, 1167, 1167, 4023605633201018842, 3951600815838664570, 251, 1167, 251, 1167, 251, 1167, 251, 1167] ++ tail) = some tail from by
      intro tail
      rfl) suffix8451
  | decide +kernel

theorem ok_root_4_9_9_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.r.l T5_9.l.r suffix8451 = some suffix8452 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.r.l T5_9.l.r ([3492647070671583010] ++ tail) = some tail from by
      intro tail
      rfl) suffix8452
  | decide +kernel

theorem ok_root_4_9_9_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.r.r T5_9.l.l suffix8452 = some suffix8484 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.r.r T5_9.l.l ([0, 1527, 3745130125049672582, 1527, 3835219709791556342, 4239716842588329706, 4104688018763749042, 1527, 4239752027027560050, 251, 3673283637420397198, 1527, 1527, 251, 4113704014111544954, 251, 4275798416232609306, 3745182901624460222, 3736052556958430290, 1527, 4194672050137626562, 4068641629491566434, 1527, 4203688045544167234, 251, 3655181277879964550, 1527, 1527, 251, 1167, 251, 1527] ++ tail) = some tail from by
      intro tail
      rfl) suffix8484
  | decide +kernel

theorem ok_root_4_9_9_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.r.r T5_9.l.r suffix8484 = some suffix8485 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.r.r T5_9.l.r ([3870931847008663018] ++ tail) = some tail from by
      intro tail
      rfl) suffix8485
  | decide +kernel

theorem ok_root_4_9_9_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.r.l T5_9.l.l suffix8485 = some suffix8518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.r.l T5_9.l.l ([0, 775, 775, 775, 775, 251, 775, 251, 775, 775, 775, 775, 775, 251, 775, 251, 775, 1167, 1167, 775, 775, 1167, 1167, 1167, 775, 775, 775, 775, 775, 1167, 775, 251, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix8518
  | decide +kernel

theorem ok_root_4_9_9_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.r.l T5_9.l.r suffix8518 = some suffix8519 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.r.l T5_9.l.r ([3011997762782404982] ++ tail) = some tail from by
      intro tail
      rfl) suffix8519
  | decide +kernel

theorem ok_root_4_9_9_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.r.r T5_9.l.l suffix8519 = some suffix8552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.r.r T5_9.l.l ([0, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 251, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix8552
  | decide +kernel

theorem ok_root_4_9_9_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.r.r T5_9.l.r suffix8552 = some suffix8553 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.r.r T5_9.l.r ([3147097402136649734] ++ tail) = some tail from by
      intro tail
      rfl) suffix8553
  | decide +kernel

theorem ok_root_4_9_9_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.r.l T5_9.l.l suffix8553 = some suffix8586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.r.l T5_9.l.l ([0, 251, 1167, 251, 251, 251, 251, 251, 231, 251, 251, 251, 231, 231, 231, 231, 231, 251, 1167, 251, 1167, 251, 251, 251, 251, 251, 1167, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix8586
  | decide +kernel

theorem ok_root_4_9_9_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.r.l T5_9.l.r suffix8586 = some suffix8619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.r.l T5_9.l.r ([0, 1167, 1167, 775, 1167, 1167, 1167, 1167, 1167, 775, 1167, 775, 775, 231, 1167, 231, 231, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 775, 775, 1167, 1167, 775, 1167] ++ tail) = some tail from by
      intro tail
      rfl) suffix8619
  | decide +kernel

theorem ok_root_4_9_9_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.r.r T5_9.l.l suffix8619 = some suffix8652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.r.r T5_9.l.l ([0, 251, 775, 251, 775, 251, 251, 251, 251, 251, 251, 251, 775, 231, 231, 251, 231, 251, 775, 251, 775, 251, 251, 251, 251, 251, 251, 251, 775, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix8652
  | decide +kernel

theorem ok_root_4_9_9_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.r.r T5_9.l.r suffix8652 = some suffix8685 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.r.r T5_9.l.r ([0, 775, 775, 775, 775, 1167, 1167, 775, 4032744774044259778, 775, 775, 775, 775, 231, 231, 231, 775, 775, 775, 775, 775, 1167, 1167, 4113712810154235554, 3987691185534105202, 775, 775, 775, 775, 775, 775, 775, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix8685
  | decide +kernel

theorem ok_root_4_9_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_9.l.v) T1_6.r T2_7.l T3_4.l T4_9.r T5_9.l suffix8085 = some suffix8685 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_7.l T3_4.l T4_9.r T5_9.l suffix8086 = some suffix8685
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8414)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8158)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8090)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8088)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8087)
            · exact ok_root_4_9_9_b18_b0
            · exact ok_root_4_9_9_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8089)
            · exact ok_root_4_9_9_b18_b2
            · exact ok_root_4_9_9_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8124)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8123)
            · exact ok_root_4_9_9_b18_b4
            · exact ok_root_4_9_9_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8157)
            · exact ok_root_4_9_9_b18_b6
            · exact ok_root_4_9_9_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8282)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8221)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8191)
            · exact ok_root_4_9_9_b18_b8
            · exact ok_root_4_9_9_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8254)
            · exact ok_root_4_9_9_b18_b10
            · exact ok_root_4_9_9_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8348)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8315)
            · exact ok_root_4_9_9_b18_b12
            · exact ok_root_4_9_9_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8381)
            · exact ok_root_4_9_9_b18_b14
            · exact ok_root_4_9_9_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8485)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8418)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8416)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8415)
            · exact ok_root_4_9_9_b18_b16
            · exact ok_root_4_9_9_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8417)
            · exact ok_root_4_9_9_b18_b18
            · exact ok_root_4_9_9_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8452)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8451)
            · exact ok_root_4_9_9_b18_b20
            · exact ok_root_4_9_9_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8484)
            · exact ok_root_4_9_9_b18_b22
            · exact ok_root_4_9_9_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8553)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8519)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8518)
            · exact ok_root_4_9_9_b18_b24
            · exact ok_root_4_9_9_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8552)
            · exact ok_root_4_9_9_b18_b26
            · exact ok_root_4_9_9_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8619)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8586)
            · exact ok_root_4_9_9_b18_b28
            · exact ok_root_4_9_9_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8652)
            · exact ok_root_4_9_9_b18_b30
            · exact ok_root_4_9_9_b18_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_07
