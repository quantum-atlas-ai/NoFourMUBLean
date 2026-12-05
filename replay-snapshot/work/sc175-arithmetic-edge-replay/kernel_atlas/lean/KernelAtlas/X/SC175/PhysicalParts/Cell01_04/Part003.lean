import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_04.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_4_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_0.l.v) T1_1.l T2_4.l T3_8.r T4_4.r T5_0.l suffix2648 = some suffix2648 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_0.l.v) T1_1.l T2_4.l T3_8.r T4_4.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2648
  | decide +kernel

theorem ok_root_8_4_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_0.r.v) T1_1.l T2_4.l T3_8.r T4_4.r T5_0.r suffix2648 = some suffix2651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_0.r.v) T1_1.l T2_4.l T3_8.r T4_4.r T5_0.r ([0, 2750505243639533574, 2408807009164693510] ++ tail) = some tail from by
      intro tail
      rfl) suffix2651
  | decide +kernel

theorem ok_root_8_4_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_0.l.v) T1_1.l T2_4.r T3_8.l T4_4.l T5_0.l suffix2651 = some suffix2651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_0.l.v) T1_1.l T2_4.r T3_8.l T4_4.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2651
  | decide +kernel

theorem ok_root_8_4_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_0.r.v) T1_1.l T2_4.r T3_8.l T4_4.l T5_0.r suffix2651 = some suffix2651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_0.r.v) T1_1.l T2_4.r T3_8.l T4_4.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2651
  | decide +kernel

theorem ok_root_8_4_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_0.l.v) T1_1.l T2_4.r T3_8.l T4_4.r T5_0.l suffix2651 = some suffix2651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_0.l.v) T1_1.l T2_4.r T3_8.l T4_4.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2651
  | decide +kernel

theorem ok_root_8_4_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_0.r.v) T1_1.l T2_4.r T3_8.l T4_4.r T5_0.r suffix2651 = some suffix2651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_0.r.v) T1_1.l T2_4.r T3_8.l T4_4.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2651
  | decide +kernel

theorem ok_root_8_4_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_0.l.v) T1_1.l T2_4.r T3_8.r T4_4.l T5_0.l suffix2651 = some suffix2652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_0.l.v) T1_1.l T2_4.r T3_8.r T4_4.l T5_0.l ([2839443125673254918] ++ tail) = some tail from by
      intro tail
      rfl) suffix2652
  | decide +kernel

theorem ok_root_8_4_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_0.r.v) T1_1.l T2_4.r T3_8.r T4_4.l T5_0.r suffix2652 = some suffix2661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_0.r.v) T1_1.l T2_4.r T3_8.r T4_4.l T5_0.r ([0, 3653978845430812678, 3681377919959900166, 1, 3254529016466415622, 3182085128280190982, 3272429143134699526, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2661
  | decide +kernel

theorem ok_root_8_4_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_0.l.v) T1_1.l T2_4.r T3_8.r T4_4.r T5_0.l suffix2661 = some suffix2661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_0.l.v) T1_1.l T2_4.r T3_8.r T4_4.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2661
  | decide +kernel

theorem ok_root_8_4_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_0.r.v) T1_1.l T2_4.r T3_8.r T4_4.r T5_0.r suffix2661 = some suffix2661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_0.r.v) T1_1.l T2_4.r T3_8.r T4_4.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2661
  | decide +kernel

theorem ok_root_8_4_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_0.l.v) T1_1.r T2_4.l T3_8.l T4_4.l T5_0.l suffix2661 = some suffix2661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_0.l.v) T1_1.r T2_4.l T3_8.l T4_4.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2661
  | decide +kernel

theorem ok_root_8_4_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_0.r.v) T1_1.r T2_4.l T3_8.l T4_4.l T5_0.r suffix2661 = some suffix2662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_0.r.v) T1_1.r T2_4.l T3_8.l T4_4.l T5_0.r ([2894948255940014086] ++ tail) = some tail from by
      intro tail
      rfl) suffix2662
  | decide +kernel

theorem ok_root_8_4_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_0.l.v) T1_1.r T2_4.l T3_8.l T4_4.r T5_0.l suffix2662 = some suffix2662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_0.l.v) T1_1.r T2_4.l T3_8.l T4_4.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2662
  | decide +kernel

theorem ok_root_8_4_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_0.r.v) T1_1.r T2_4.l T3_8.l T4_4.r T5_0.r suffix2662 = some suffix2662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_0.r.v) T1_1.r T2_4.l T3_8.l T4_4.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2662
  | decide +kernel

theorem ok_root_8_4_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_4.l.v).add T5_0.l.v) T1_1.r T2_4.l T3_8.r T4_4.l T5_0.l suffix2662 = some suffix2663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_4.l.v).add T5_0.l.v) T1_1.r T2_4.l T3_8.r T4_4.l T5_0.l ([1143304911723524102] ++ tail) = some tail from by
      intro tail
      rfl) suffix2663
  | decide +kernel

theorem ok_root_8_4_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_4.l.v).add T5_0.r.v) T1_1.r T2_4.l T3_8.r T4_4.l T5_0.r suffix2663 = some suffix2673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_4.l.v).add T5_0.r.v) T1_1.r T2_4.l T3_8.r T4_4.l T5_0.r ([0, 2453859271921734094, 1107881820864475958, 1814673580142785310, 1932039909157744862, 2886037727775649798, 2228741403942932486, 2534915269326876878, 2633915708269096966, 2282652117609857686] ++ tail) = some tail from by
      intro tail
      rfl) suffix2673
  | decide +kernel

theorem ok_root_8_4_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_0.l.v) T1_1.r T2_4.l T3_8.r T4_4.r T5_0.l suffix2673 = some suffix2673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_0.l.v) T1_1.r T2_4.l T3_8.r T4_4.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2673
  | decide +kernel

theorem ok_root_8_4_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_0.r.v) T1_1.r T2_4.l T3_8.r T4_4.r T5_0.r suffix2673 = some suffix2673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_0.r.v) T1_1.r T2_4.l T3_8.r T4_4.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2673
  | decide +kernel

theorem ok_root_8_4_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_0.l.v) T1_1.r T2_4.r T3_8.l T4_4.l T5_0.l suffix2673 = some suffix2673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_0.l.v) T1_1.r T2_4.r T3_8.l T4_4.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2673
  | decide +kernel

theorem ok_root_8_4_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_0.r.v) T1_1.r T2_4.r T3_8.l T4_4.l T5_0.r suffix2673 = some suffix2673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_0.r.v) T1_1.r T2_4.r T3_8.l T4_4.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2673
  | decide +kernel

theorem ok_root_8_4_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_0.l.v) T1_1.r T2_4.r T3_8.l T4_4.r T5_0.l suffix2673 = some suffix2673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_0.l.v) T1_1.r T2_4.r T3_8.l T4_4.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2673
  | decide +kernel

theorem ok_root_8_4_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_0.r.v) T1_1.r T2_4.r T3_8.l T4_4.r T5_0.r suffix2673 = some suffix2673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_0.r.v) T1_1.r T2_4.r T3_8.l T4_4.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2673
  | decide +kernel

theorem ok_root_8_4_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_0.l.v) T1_1.r T2_4.r T3_8.r T4_4.l T5_0.l suffix2673 = some suffix2673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_0.l.v) T1_1.r T2_4.r T3_8.r T4_4.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2673
  | decide +kernel

theorem ok_root_8_4_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_0.r.v) T1_1.r T2_4.r T3_8.r T4_4.l T5_0.r suffix2673 = some suffix2678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_0.r.v) T1_1.r T2_4.r T3_8.r T4_4.l T5_0.r ([0, 5, 2984791824971776006, 1, 2705849745278886110] ++ tail) = some tail from by
      intro tail
      rfl) suffix2678
  | decide +kernel

theorem ok_root_8_4_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_0.l.v) T1_1.r T2_4.r T3_8.r T4_4.r T5_0.l suffix2678 = some suffix2678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_0.l.v) T1_1.r T2_4.r T3_8.r T4_4.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2678
  | decide +kernel

theorem ok_root_8_4_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_0.r.v) T1_1.r T2_4.r T3_8.r T4_4.r T5_0.r suffix2678 = some suffix2678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_0.r.v) T1_1.r T2_4.r T3_8.r T4_4.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2678
  | decide +kernel

theorem ok_root_8_4_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_4.v).add T3_8.v).add T4_4.v).add T5_0.v) T1_1 T2_4 T3_8 T4_4 T5_0 suffix2355 = some suffix2678 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_4 T3_8 T4_4 T5_0 suffix2356 = some suffix2678
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2661)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2651)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2360)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2360)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2356)
            · exact ok_root_8_4_0_b0
            · exact ok_root_8_4_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2360)
            · exact ok_root_8_4_0_b2
            · exact ok_root_8_4_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2648)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2366)
            · exact ok_root_8_4_0_b4
            · exact ok_root_8_4_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2648)
            · exact ok_root_8_4_0_b6
            · exact ok_root_8_4_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2651)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2651)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2651)
            · exact ok_root_8_4_0_b8
            · exact ok_root_8_4_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2651)
            · exact ok_root_8_4_0_b10
            · exact ok_root_8_4_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2652)
            · exact ok_root_8_4_0_b12
            · exact ok_root_8_4_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2661)
            · exact ok_root_8_4_0_b14
            · exact ok_root_8_4_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2673)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2662)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2662)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2661)
            · exact ok_root_8_4_0_b16
            · exact ok_root_8_4_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2662)
            · exact ok_root_8_4_0_b18
            · exact ok_root_8_4_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2673)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2663)
            · exact ok_root_8_4_0_b20
            · exact ok_root_8_4_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2673)
            · exact ok_root_8_4_0_b22
            · exact ok_root_8_4_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2673)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2673)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2673)
            · exact ok_root_8_4_0_b24
            · exact ok_root_8_4_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2673)
            · exact ok_root_8_4_0_b26
            · exact ok_root_8_4_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2678)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2673)
            · exact ok_root_8_4_0_b28
            · exact ok_root_8_4_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2678)
            · exact ok_root_8_4_0_b30
            · exact ok_root_8_4_0_b31

theorem ok_root_8_4_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_4.l T3_8.l T4_4.l T5_1.l suffix2679 = some suffix2680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_4.l T3_8.l T4_4.l T5_1.l ([4604539198920188634] ++ tail) = some tail from by
      intro tail
      rfl) suffix2680
  | decide +kernel

theorem ok_root_8_4_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_4.l T3_8.l T4_4.l T5_1.r suffix2680 = some suffix2681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_4.l T3_8.l T4_4.l T5_1.r ([3129056168646336998] ++ tail) = some tail from by
      intro tail
      rfl) suffix2681
  | decide +kernel

theorem ok_root_8_4_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_4.l T3_8.l T4_4.r T5_1.l suffix2681 = some suffix2681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_4.l T3_8.l T4_4.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2681
  | decide +kernel

theorem ok_root_8_4_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_4.l T3_8.l T4_4.r T5_1.r suffix2681 = some suffix2681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_4.l T3_8.l T4_4.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2681
  | decide +kernel

theorem ok_root_8_4_1_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_4.l.l T5_1.l.l suffix2682 = some suffix2715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_4.l.l T5_1.l.l ([0, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 703, 719, 719, 719, 3353959407878643718, 3417128215199440902, 3299881242525208582, 3363036881472102406, 719, 719, 719, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix2715
  | decide +kernel

theorem ok_root_8_4_1_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_4.l.l T5_1.l.r suffix2715 = some suffix2716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_4.l.l T5_1.l.r ([3255016220866912662] ++ tail) = some tail from by
      intro tail
      rfl) suffix2716
  | decide +kernel

theorem ok_root_8_4_1_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_4.l.r T5_1.l.l suffix2716 = some suffix2717 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_4.l.r T5_1.l.l ([3218904530321166342] ++ tail) = some tail from by
      intro tail
      rfl) suffix2717
  | decide +kernel

theorem ok_root_8_4_1_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_4.l.r T5_1.l.r suffix2717 = some suffix2718 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_4.l.r T5_1.l.r ([3309209027143835654] ++ tail) = some tail from by
      intro tail
      rfl) suffix2718
  | decide +kernel

theorem ok_root_8_4_1_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_4.l.l T5_1.l.l suffix2718 = some suffix2751 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_4.l.l T5_1.l.l ([0, 719, 719, 719, 719, 275, 719, 719, 719, 719, 719, 719, 719, 275, 719, 275, 719, 703, 703, 719, 719, 275, 703, 719, 719, 719, 719, 719, 719, 275, 719, 275, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix2751
  | decide +kernel

theorem ok_root_8_4_1_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_4.l.l T5_1.l.r suffix2751 = some suffix2784 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_4.l.l T5_1.l.r ([0, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix2784
  | decide +kernel

theorem ok_root_8_4_1_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_4.l.r T5_1.l.l suffix2784 = some suffix2817 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_4.l.r T5_1.l.l ([0, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix2817
  | decide +kernel

theorem ok_root_8_4_1_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_4.l.r T5_1.l.r suffix2817 = some suffix2850 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_4.l.r T5_1.l.r ([0, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix2850
  | decide +kernel

theorem ok_root_8_4_1_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_4.l.l T5_1.l.l suffix2850 = some suffix2851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_4.l.l T5_1.l.l ([3484229880611905542] ++ tail) = some tail from by
      intro tail
      rfl) suffix2851
  | decide +kernel

theorem ok_root_8_4_1_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_4.l.l T5_1.l.r suffix2851 = some suffix2852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_4.l.l T5_1.l.r ([3520601141541453830] ++ tail) = some tail from by
      intro tail
      rfl) suffix2852
  | decide +kernel

theorem ok_root_8_4_1_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_4.l.r T5_1.l.l suffix2852 = some suffix2853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_4.l.r T5_1.l.l ([3308668968925782022] ++ tail) = some tail from by
      intro tail
      rfl) suffix2853
  | decide +kernel

theorem ok_root_8_4_1_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_4.l.r T5_1.l.r suffix2853 = some suffix2854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_4.l.r T5_1.l.r ([3344943558689529862] ++ tail) = some tail from by
      intro tail
      rfl) suffix2854
  | decide +kernel

theorem ok_root_8_4_1_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_4.l.l T5_1.l.l suffix2854 = some suffix2887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_4.l.l T5_1.l.l ([0, 719, 719, 719, 719, 275, 719, 275, 719, 3969818689731780614, 3997077339999076358, 3753839524467048454, 3781063041872535558, 275, 4303031800950972422, 275, 3961022300562235398, 275, 719, 719, 719, 275, 275, 275, 719, 3673161162661085190, 3727388681328803846, 3529134107054235654, 3574328072531124230, 275, 275, 275, 3673363180939853830] ++ tail) = some tail from by
      intro tail
      rfl) suffix2887
  | decide +kernel

theorem ok_root_8_4_1_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_4.l.l T5_1.l.r suffix2887 = some suffix2888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_4.l.l T5_1.l.r ([3628581893884387462] ++ tail) = some tail from by
      intro tail
      rfl) suffix2888
  | decide +kernel

theorem ok_root_8_4_1_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_4.l.r T5_1.l.l suffix2888 = some suffix2889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_4.l.r T5_1.l.l ([3317605923923296262] ++ tail) = some tail from by
      intro tail
      rfl) suffix2889
  | decide +kernel

theorem ok_root_8_4_1_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_4.l.r T5_1.l.r suffix2889 = some suffix2890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_4.l.r T5_1.l.r ([3389979512122515462] ++ tail) = some tail from by
      intro tail
      rfl) suffix2890
  | decide +kernel

theorem ok_root_8_4_1_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_4.l.l T5_1.l.l suffix2890 = some suffix2891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_4.l.l T5_1.l.l ([2894948152793440662] ++ tail) = some tail from by
      intro tail
      rfl) suffix2891
  | decide +kernel

theorem ok_root_8_4_1_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_4.l.l T5_1.l.r suffix2891 = some suffix2892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_4.l.l T5_1.l.r ([2912848202193986230] ++ tail) = some tail from by
      intro tail
      rfl) suffix2892
  | decide +kernel

theorem ok_root_8_4_1_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_4.l.r T5_1.l.l suffix2892 = some suffix2893 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_4.l.r T5_1.l.l ([3012156178092314630] ++ tail) = some tail from by
      intro tail
      rfl) suffix2893
  | decide +kernel

theorem ok_root_8_4_1_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_4.l.r T5_1.l.r suffix2893 = some suffix2894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_4.l.r T5_1.l.r ([3021048942426833230] ++ tail) = some tail from by
      intro tail
      rfl) suffix2894
  | decide +kernel

theorem ok_root_8_4_1_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_4.l.l T5_1.l.l suffix2894 = some suffix2927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_4.l.l T5_1.l.l ([0, 703, 703, 719, 719, 275, 703, 719, 719, 719, 719, 719, 719, 275, 719, 275, 719, 703, 703, 719, 719, 703, 703, 719, 703, 2642808146278204086, 2723758590470431542, 2705946501878596038, 719, 275, 703, 719, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix2927
  | decide +kernel

theorem ok_root_8_4_1_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_4.l.l T5_1.l.r suffix2927 = some suffix2928 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_4.l.l T5_1.l.r ([2687729793535132638] ++ tail) = some tail from by
      intro tail
      rfl) suffix2928
  | decide +kernel

theorem ok_root_8_4_1_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_4.l.r T5_1.l.l suffix2928 = some suffix2929 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_4.l.r T5_1.l.l ([2643177581996822662] ++ tail) = some tail from by
      intro tail
      rfl) suffix2929
  | decide +kernel

theorem ok_root_8_4_1_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_4.l.r T5_1.l.r suffix2929 = some suffix2930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_4.l.r T5_1.l.r ([2768952916385088062] ++ tail) = some tail from by
      intro tail
      rfl) suffix2930
  | decide +kernel

theorem ok_root_8_4_1_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_4.l.l T5_1.l.l suffix2930 = some suffix2931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_4.l.l T5_1.l.l ([3219057869834805254] ++ tail) = some tail from by
      intro tail
      rfl) suffix2931
  | decide +kernel

theorem ok_root_8_4_1_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_4.l.l T5_1.l.r suffix2931 = some suffix2932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_4.l.l T5_1.l.r ([3156007397809054030] ++ tail) = some tail from by
      intro tail
      rfl) suffix2932
  | decide +kernel

theorem ok_root_8_4_1_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_4.l.r T5_1.l.l suffix2932 = some suffix2933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_4.l.r T5_1.l.l ([3146912718312595462] ++ tail) = some tail from by
      intro tail
      rfl) suffix2933
  | decide +kernel

theorem ok_root_8_4_1_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_4.l.r T5_1.l.r suffix2933 = some suffix2934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_4.l.r T5_1.l.r ([3219154601104941062] ++ tail) = some tail from by
      intro tail
      rfl) suffix2934
  | decide +kernel

theorem ok_root_8_4_1_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_4.l.l T5_1.l.l suffix2934 = some suffix2967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_4.l.l T5_1.l.l ([0, 3237045802713866366, 3182932238550016398, 3210041960113942534, 719, 275, 275, 275, 719, 3443934531955843078, 3453029469012033646, 3353871558592405510, 3417044781122822150, 275, 275, 275, 3417071040678600774, 2921908177956790718, 2948841814874481254, 2976039334310822102, 2984940980553916838, 275, 2813742622196564798, 275, 2840852180773790318, 3182993811117547694, 3164926636116828542, 3201069850855223302, 3192027398634545342, 275, 3074832653403808326, 275, 3092939410772803958] ++ tail) = some tail from by
      intro tail
      rfl) suffix2967
  | decide +kernel

theorem ok_root_8_4_1_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_4.l.l T5_1.l.r suffix2967 = some suffix2968 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_4.l.l T5_1.l.r ([3047894618573529662] ++ tail) = some tail from by
      intro tail
      rfl) suffix2968
  | decide +kernel

theorem ok_root_8_4_1_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_4.l.r T5_1.l.l suffix2968 = some suffix2969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_4.l.r T5_1.l.l ([3038940633515360262] ++ tail) = some tail from by
      intro tail
      rfl) suffix2969
  | decide +kernel

theorem ok_root_8_4_1_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_4.l.r T5_1.l.r suffix2969 = some suffix2970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_4.l.r T5_1.l.r ([3120128134371557502] ++ tail) = some tail from by
      intro tail
      rfl) suffix2970
  | decide +kernel

theorem ok_root_8_4_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_4.l T3_8.r T4_4.l T5_1.l suffix2681 = some suffix2970 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_4.l T3_8.r T4_4.l T5_1.l suffix2682 = some suffix2970
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2890)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2850)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2718)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2716)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2715)
            · exact ok_root_8_4_1_b4_b0
            · exact ok_root_8_4_1_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2717)
            · exact ok_root_8_4_1_b4_b2
            · exact ok_root_8_4_1_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2784)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2751)
            · exact ok_root_8_4_1_b4_b4
            · exact ok_root_8_4_1_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2817)
            · exact ok_root_8_4_1_b4_b6
            · exact ok_root_8_4_1_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2854)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2852)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2851)
            · exact ok_root_8_4_1_b4_b8
            · exact ok_root_8_4_1_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2853)
            · exact ok_root_8_4_1_b4_b10
            · exact ok_root_8_4_1_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2888)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2887)
            · exact ok_root_8_4_1_b4_b12
            · exact ok_root_8_4_1_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2889)
            · exact ok_root_8_4_1_b4_b14
            · exact ok_root_8_4_1_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2930)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2894)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2892)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2891)
            · exact ok_root_8_4_1_b4_b16
            · exact ok_root_8_4_1_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2893)
            · exact ok_root_8_4_1_b4_b18
            · exact ok_root_8_4_1_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2928)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2927)
            · exact ok_root_8_4_1_b4_b20
            · exact ok_root_8_4_1_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2929)
            · exact ok_root_8_4_1_b4_b22
            · exact ok_root_8_4_1_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2934)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2932)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2931)
            · exact ok_root_8_4_1_b4_b24
            · exact ok_root_8_4_1_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2933)
            · exact ok_root_8_4_1_b4_b26
            · exact ok_root_8_4_1_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2968)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2967)
            · exact ok_root_8_4_1_b4_b28
            · exact ok_root_8_4_1_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2969)
            · exact ok_root_8_4_1_b4_b30
            · exact ok_root_8_4_1_b4_b31

theorem ok_root_8_4_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_4.l T3_8.r T4_4.l T5_1.r suffix2970 = some suffix2984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_4.l T3_8.r T4_4.l T5_1.r ([0, 3137940222749475542, 3201113762776506726, 3047850638158291958, 3066040958386004558, 3011971374561526614, 3371982268131238494, 3381213767607451790, 13, 13, 2822864170585064246, 13, 3011848229326406454, 3066023366191727062] ++ tail) = some tail from by
      intro tail
      rfl) suffix2984
  | decide +kernel

theorem ok_root_8_4_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_4.l T3_8.r T4_4.r T5_1.l suffix2984 = some suffix2995 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_4.l T3_8.r T4_4.r T5_1.l ([0, 3219023114577756166, 2948807801867317254, 3093115787451211782, 3047939500013518854, 1, 3227841524199620614, 2715068565252485126, 2895229627698978910, 3002806703951437830, 3102052523715682310] ++ tail) = some tail from by
      intro tail
      rfl) suffix2995
  | decide +kernel

theorem ok_root_8_4_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_4.l T3_8.r T4_4.r T5_1.r suffix2995 = some suffix2996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_4.l T3_8.r T4_4.r T5_1.r ([3003158161690984454] ++ tail) = some tail from by
      intro tail
      rfl) suffix2996
  | decide +kernel

theorem ok_root_8_4_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_4.r T3_8.l T4_4.l T5_1.l suffix2996 = some suffix2996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_4.r T3_8.l T4_4.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2996
  | decide +kernel

theorem ok_root_8_4_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_4.r T3_8.l T4_4.l T5_1.r suffix2996 = some suffix2996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_4.r T3_8.l T4_4.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2996
  | decide +kernel

theorem ok_root_8_4_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_4.r T3_8.l T4_4.r T5_1.l suffix2996 = some suffix2996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_4.r T3_8.l T4_4.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2996
  | decide +kernel

theorem ok_root_8_4_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_4.r T3_8.l T4_4.r T5_1.r suffix2996 = some suffix2996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_4.r T3_8.l T4_4.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2996
  | decide +kernel

theorem ok_root_8_4_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_4.r T3_8.r T4_4.l T5_1.l suffix2996 = some suffix3007 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_4.r T3_8.r T4_4.l T5_1.l ([0, 3726817832695554054, 3763259389384171526, 1, 3452678483990913030, 3299802035119759366, 3362782009803595782, 3399056642420514910, 3209677592251383814, 3272965009397448710, 3461492212241154054] ++ tail) = some tail from by
      intro tail
      rfl) suffix3007
  | decide +kernel

theorem ok_root_8_4_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_4.r T3_8.r T4_4.l T5_1.r suffix3007 = some suffix3008 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_4.r T3_8.r T4_4.l T5_1.r ([3156069451555020806] ++ tail) = some tail from by
      intro tail
      rfl) suffix3008
  | decide +kernel

theorem ok_root_8_4_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_4.r T3_8.r T4_4.r T5_1.l suffix3008 = some suffix3009 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_4.r T3_8.r T4_4.r T5_1.l ([2876429572095074310] ++ tail) = some tail from by
      intro tail
      rfl) suffix3009
  | decide +kernel

theorem ok_root_8_4_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_4.r T3_8.r T4_4.r T5_1.r suffix3009 = some suffix3010 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_4.r T3_8.r T4_4.r T5_1.r ([2939782904007852038] ++ tail) = some tail from by
      intro tail
      rfl) suffix3010
  | decide +kernel

theorem ok_root_8_4_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_4.l T3_8.l T4_4.l T5_1.l suffix3010 = some suffix3011 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_4.l T3_8.l T4_4.l T5_1.l ([2948841814874612198] ++ tail) = some tail from by
      intro tail
      rfl) suffix3011
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_04
