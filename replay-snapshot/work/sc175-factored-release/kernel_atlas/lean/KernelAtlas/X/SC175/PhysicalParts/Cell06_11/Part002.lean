import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_11.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_3_2_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.l T3_2.r.r T4_3.r.l T5_2.r.r suffix2541 = some suffix2542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.l T3_2.r.r T4_3.r.l T5_2.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2542
  | decide +kernel

theorem ok_root_2_3_2_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.l T3_2.r.r T4_3.r.r T5_2.r.l suffix2542 = some suffix2543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.l T3_2.r.r T4_3.r.r T5_2.r.l ([3940656601576282506] ++ tail) = some tail from by
      intro tail
      rfl) suffix2543
  | decide +kernel

theorem ok_root_2_3_2_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.l T3_2.r.r T4_3.r.r T5_2.r.r suffix2543 = some suffix2544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.l T3_2.r.r T4_3.r.r T5_2.r.r ([3859592065571248130] ++ tail) = some tail from by
      intro tail
      rfl) suffix2544
  | decide +kernel

theorem ok_root_2_3_2_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.r T3_2.r.l T4_3.r.l T5_2.r.l suffix2544 = some suffix2577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.r T3_2.r.l T4_3.r.l T5_2.r.l ([0, 355, 355, 355, 355, 355, 355, 355, 355, 163, 163, 163, 355, 163, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix2577
  | decide +kernel

theorem ok_root_2_3_2_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.r T3_2.r.l T4_3.r.l T5_2.r.r suffix2577 = some suffix2610 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.r T3_2.r.l T4_3.r.l T5_2.r.r ([0, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355] ++ tail) = some tail from by
      intro tail
      rfl) suffix2610
  | decide +kernel

theorem ok_root_2_3_2_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.r T3_2.r.l T4_3.r.r T5_2.r.l suffix2610 = some suffix2642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.r T3_2.r.l T4_3.r.r T5_2.r.l ([0, 355, 355, 355, 355, 355, 9, 355, 355, 355, 9, 355, 355, 355, 9, 355, 355, 355, 9, 355, 355, 355, 9, 355, 355, 355, 9, 355, 355, 355, 9, 355] ++ tail) = some tail from by
      intro tail
      rfl) suffix2642
  | decide +kernel

theorem ok_root_2_3_2_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.r T3_2.r.l T4_3.r.r T5_2.r.r suffix2642 = some suffix2675 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.r T3_2.r.l T4_3.r.r T5_2.r.r ([0, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355] ++ tail) = some tail from by
      intro tail
      rfl) suffix2675
  | decide +kernel

theorem ok_root_2_3_2_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.r T3_2.r.r T4_3.r.l T5_2.r.l suffix2675 = some suffix2676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.r T3_2.r.r T4_3.r.l T5_2.r.l ([3458771793131617266] ++ tail) = some tail from by
      intro tail
      rfl) suffix2676
  | decide +kernel

theorem ok_root_2_3_2_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.r T3_2.r.r T4_3.r.l T5_2.r.r suffix2676 = some suffix2706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.r T3_2.r.r T4_3.r.l T5_2.r.r ([0, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355] ++ tail) = some tail from by
      intro tail
      rfl) suffix2706
  | decide +kernel

theorem ok_root_2_3_2_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.r T3_2.r.r T4_3.r.r T5_2.r.l suffix2706 = some suffix2707 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.r T3_2.r.r T4_3.r.r T5_2.r.l ([3387329401879272186] ++ tail) = some tail from by
      intro tail
      rfl) suffix2707
  | decide +kernel

theorem ok_root_2_3_2_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.r T3_2.r.r T4_3.r.r T5_2.r.r suffix2707 = some suffix2740 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.r T3_2.r.r T4_3.r.r T5_2.r.r ([0, 355, 355, 355, 355, 355, 355, 3589692721524120162, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355] ++ tail) = some tail from by
      intro tail
      rfl) suffix2740
  | decide +kernel

theorem ok_root_2_3_2_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.l T3_2.r.l T4_3.r.l T5_2.r.l suffix2740 = some suffix2741 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.l T3_2.r.l T4_3.r.l T5_2.r.l ([4454066477768049922] ++ tail) = some tail from by
      intro tail
      rfl) suffix2741
  | decide +kernel

theorem ok_root_2_3_2_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.l T3_2.r.l T4_3.r.l T5_2.r.r suffix2741 = some suffix2742 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.l T3_2.r.l T4_3.r.l T5_2.r.r ([4373002147607151318] ++ tail) = some tail from by
      intro tail
      rfl) suffix2742
  | decide +kernel

theorem ok_root_2_3_2_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.l T3_2.r.l T4_3.r.r T5_2.r.l suffix2742 = some suffix2743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.l T3_2.r.l T4_3.r.r T5_2.r.l ([4419083441305821966] ++ tail) = some tail from by
      intro tail
      rfl) suffix2743
  | decide +kernel

theorem ok_root_2_3_2_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.l T3_2.r.l T4_3.r.r T5_2.r.r suffix2743 = some suffix2744 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.l T3_2.r.l T4_3.r.r T5_2.r.r ([4608015139573325846] ++ tail) = some tail from by
      intro tail
      rfl) suffix2744
  | decide +kernel

theorem ok_root_2_3_2_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.l T3_2.r.r T4_3.r.l T5_2.r.l suffix2744 = some suffix2745 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.l T3_2.r.r T4_3.r.l T5_2.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2745
  | decide +kernel

theorem ok_root_2_3_2_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.l T3_2.r.r T4_3.r.l T5_2.r.r suffix2745 = some suffix2746 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.l T3_2.r.r T4_3.r.l T5_2.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2746
  | decide +kernel

theorem ok_root_2_3_2_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.l T3_2.r.r T4_3.r.r T5_2.r.l suffix2746 = some suffix2747 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.l T3_2.r.r T4_3.r.r T5_2.r.l ([4544138565131302258] ++ tail) = some tail from by
      intro tail
      rfl) suffix2747
  | decide +kernel

theorem ok_root_2_3_2_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.l T3_2.r.r T4_3.r.r T5_2.r.r suffix2747 = some suffix2748 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.l T3_2.r.r T4_3.r.r T5_2.r.r ([4481088539179189102] ++ tail) = some tail from by
      intro tail
      rfl) suffix2748
  | decide +kernel

theorem ok_root_2_3_2_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.r T3_2.r.l T4_3.r.l T5_2.r.l suffix2748 = some suffix2781 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.r T3_2.r.l T4_3.r.l T5_2.r.l ([0, 355, 355, 355, 355, 355, 355, 355, 355, 163, 163, 163, 163, 163, 163, 163, 163, 355, 355, 355, 355, 355, 355, 355, 355, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix2781
  | decide +kernel

theorem ok_root_2_3_2_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.r T3_2.r.l T4_3.r.l T5_2.r.r suffix2781 = some suffix2814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.r T3_2.r.l T4_3.r.l T5_2.r.r ([0, 355, 355, 355, 355, 355, 355, 355, 355, 163, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355] ++ tail) = some tail from by
      intro tail
      rfl) suffix2814
  | decide +kernel

theorem ok_root_2_3_2_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.r T3_2.r.l T4_3.r.r T5_2.r.l suffix2814 = some suffix2845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.r T3_2.r.l T4_3.r.r T5_2.r.l ([0, 355, 355, 9, 355, 355, 355, 9, 355, 163, 355, 9, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 3808004677070971886, 355, 355, 355, 4005556688602096850, 355] ++ tail) = some tail from by
      intro tail
      rfl) suffix2845
  | decide +kernel

theorem ok_root_2_3_2_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.r T3_2.r.l T4_3.r.r T5_2.r.r suffix2845 = some suffix2878 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.r T3_2.r.l T4_3.r.r T5_2.r.r ([0, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355] ++ tail) = some tail from by
      intro tail
      rfl) suffix2878
  | decide +kernel

theorem ok_root_2_3_2_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.r T3_2.r.r T4_3.r.l T5_2.r.l suffix2878 = some suffix2879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.r T3_2.r.r T4_3.r.l T5_2.r.l ([3805548749498595674] ++ tail) = some tail from by
      intro tail
      rfl) suffix2879
  | decide +kernel

theorem ok_root_2_3_2_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.r T3_2.r.r T4_3.r.l T5_2.r.r suffix2879 = some suffix2880 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.r T3_2.r.r T4_3.r.l T5_2.r.r ([3742498697688623026] ++ tail) = some tail from by
      intro tail
      rfl) suffix2880
  | decide +kernel

theorem ok_root_2_3_2_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.r T3_2.r.r T4_3.r.r T5_2.r.l suffix2880 = some suffix2881 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.r T3_2.r.r T4_3.r.r T5_2.r.l ([4256180636051994546] ++ tail) = some tail from by
      intro tail
      rfl) suffix2881
  | decide +kernel

theorem ok_root_2_3_2_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.r T3_2.r.r T4_3.r.r T5_2.r.r suffix2881 = some suffix2914 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.r T3_2.r.r T4_3.r.r T5_2.r.r ([0, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355] ++ tail) = some tail from by
      intro tail
      rfl) suffix2914
  | decide +kernel

theorem ok_root_2_3_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.r.v).add T4_3.r.v).add T5_2.r.v) T1_6.r T2_11.l T3_2.r T4_3.r T5_2.r suffix2535 = some suffix2914 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_11.l T3_2.r T4_3.r T5_2.r suffix2536 = some suffix2914
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2740)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2544)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2540)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2538)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2537)
            · exact ok_root_2_3_2_b23_b0
            · exact ok_root_2_3_2_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2539)
            · exact ok_root_2_3_2_b23_b2
            · exact ok_root_2_3_2_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2542)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2541)
            · exact ok_root_2_3_2_b23_b4
            · exact ok_root_2_3_2_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2543)
            · exact ok_root_2_3_2_b23_b6
            · exact ok_root_2_3_2_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2675)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2610)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2577)
            · exact ok_root_2_3_2_b23_b8
            · exact ok_root_2_3_2_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2642)
            · exact ok_root_2_3_2_b23_b10
            · exact ok_root_2_3_2_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2706)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2676)
            · exact ok_root_2_3_2_b23_b12
            · exact ok_root_2_3_2_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2707)
            · exact ok_root_2_3_2_b23_b14
            · exact ok_root_2_3_2_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2748)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2744)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2742)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2741)
            · exact ok_root_2_3_2_b23_b16
            · exact ok_root_2_3_2_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2743)
            · exact ok_root_2_3_2_b23_b18
            · exact ok_root_2_3_2_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2746)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2745)
            · exact ok_root_2_3_2_b23_b20
            · exact ok_root_2_3_2_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2747)
            · exact ok_root_2_3_2_b23_b22
            · exact ok_root_2_3_2_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2878)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2814)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2781)
            · exact ok_root_2_3_2_b23_b24
            · exact ok_root_2_3_2_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2845)
            · exact ok_root_2_3_2_b23_b26
            · exact ok_root_2_3_2_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2880)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2879)
            · exact ok_root_2_3_2_b23_b28
            · exact ok_root_2_3_2_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2881)
            · exact ok_root_2_3_2_b23_b30
            · exact ok_root_2_3_2_b23_b31

theorem ok_root_2_3_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.r T2_11.r T3_2.l T4_3.l T5_2.l suffix2914 = some suffix3136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.r T2_11.r T3_2.l T4_3.l T5_2.l ([0, 1767145588513759230, 0, 1, 1, 163, 1, 163, 163, 163, 1, 1, 1, 883, 1, 1, 163, 163, 1, 1, 163, 163, 1812752347940528022, 1114923335642759166, 2432997237358337774, 0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 2442500840653594126, 0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 1, 1, 592849234001919998, 1, 1, 1965488715933425374, 1389116164835278846, 2028239579613962238, 1883688360932458494, 13, 1780751447418748478, 2720849149699301286, 0, 1, 2216324112085999614, 163, 163, 17, 17, 163, 163, 1, 1, 163, 163, 1, 163, 163, 163, 2684557336965554046, 2558078928825065470, 2712149968293994006, 163, 17, 17, 163, 163, 1, 1, 163, 163, 1, 1, 163, 163, 2811619530218937910, 0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 1, 1, 13, 710126833631326206, 1, 0, 163, 163, 1, 163, 163, 1, 1, 1, 163, 1, 1, 163, 163, 1, 1, 163, 2181581843793452902, 0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix3136
  | decide +kernel

theorem ok_root_2_3_2_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.l.l T4_3.l.l T5_2.r.l suffix3137 = some suffix3161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.l.l T4_3.l.l T5_2.r.l ([0, 1, 883, 883, 1, 1, 163, 883, 163, 1, 883, 883, 883, 883, 1, 883, 163, 883, 1, 883, 1, 1, 163, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3161
  | decide +kernel

theorem ok_root_2_3_2_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.l.l T4_3.l.l T5_2.r.r suffix3161 = some suffix3162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.l.l T4_3.l.l T5_2.r.r ([7048746234605214] ++ tail) = some tail from by
      intro tail
      rfl) suffix3162
  | decide +kernel

theorem ok_root_2_3_2_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.l.l T4_3.l.r T5_2.r.l suffix3162 = some suffix3194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.l.l T4_3.l.r T5_2.r.l ([0, 883, 883, 883, 883, 163, 883, 163, 163, 1, 1, 21, 163, 163, 163, 163, 883, 883, 883, 883, 163, 163, 163, 163, 883, 883, 163, 883, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix3194
  | decide +kernel

theorem ok_root_2_3_2_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.l.l T4_3.l.r T5_2.r.r suffix3194 = some suffix3221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.l.l T4_3.l.r T5_2.r.r ([0, 883, 883, 883, 883, 883, 883, 883, 21, 21, 21, 21, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883] ++ tail) = some tail from by
      intro tail
      rfl) suffix3221
  | decide +kernel

theorem ok_root_2_3_2_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.l.r T4_3.l.l T5_2.r.l suffix3221 = some suffix3252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.l.r T4_3.l.l T5_2.r.l ([0, 1, 1, 163, 1181433084181831678, 1, 17, 163, 163, 1, 163, 163, 1, 163, 163, 1, 1397004020175269886, 163, 163, 17, 17, 163, 163, 1, 1, 163, 163, 163, 1, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix3252
  | decide +kernel

theorem ok_root_2_3_2_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.l.r T4_3.l.l T5_2.r.r suffix3252 = some suffix3253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.l.r T4_3.l.l T5_2.r.r ([879327325318205438] ++ tail) = some tail from by
      intro tail
      rfl) suffix3253
  | decide +kernel

theorem ok_root_2_3_2_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.l.r T4_3.l.r T5_2.r.l suffix3253 = some suffix3286 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.l.r T4_3.l.r T5_2.r.l ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix3286
  | decide +kernel

theorem ok_root_2_3_2_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.l.r T4_3.l.r T5_2.r.r suffix3286 = some suffix3319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.l.r T4_3.l.r T5_2.r.r ([0, 883, 69818494692265982, 355, 1403, 355, 987497683060584446, 163, 355, 196164901622198270, 7216262860164878, 163, 21, 163, 420800258929061886, 163, 268011685553901566, 883, 883, 163, 355, 163, 355, 163, 355, 163, 883, 163, 883, 163, 519853216492777214, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix3319
  | decide +kernel

theorem ok_root_2_3_2_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.l.l T4_3.l.l T5_2.r.l suffix3319 = some suffix3320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.l.l T4_3.l.l T5_2.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3320
  | decide +kernel

theorem ok_root_2_3_2_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.l.l T4_3.l.l T5_2.r.r suffix3320 = some suffix3321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.l.l T4_3.l.l T5_2.r.r ([7409205986717190] ++ tail) = some tail from by
      intro tail
      rfl) suffix3321
  | decide +kernel

theorem ok_root_2_3_2_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.l.l T4_3.l.r T5_2.r.l suffix3321 = some suffix3322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.l.l T4_3.l.r T5_2.r.l ([7645671160606526] ++ tail) = some tail from by
      intro tail
      rfl) suffix3322
  | decide +kernel

theorem ok_root_2_3_2_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.l.l T4_3.l.r T5_2.r.r suffix3322 = some suffix3323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.l.l T4_3.l.r T5_2.r.r ([7716528659475774] ++ tail) = some tail from by
      intro tail
      rfl) suffix3323
  | decide +kernel

theorem ok_root_2_3_2_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.l.r T4_3.l.l T5_2.r.l suffix3323 = some suffix3324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.l.r T4_3.l.l T5_2.r.l ([925017751340331006] ++ tail) = some tail from by
      intro tail
      rfl) suffix3324
  | decide +kernel

theorem ok_root_2_3_2_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.l.r T4_3.l.l T5_2.r.r suffix3324 = some suffix3325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.l.r T4_3.l.l T5_2.r.r ([195813387880517630] ++ tail) = some tail from by
      intro tail
      rfl) suffix3325
  | decide +kernel

theorem ok_root_2_3_2_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.l.r T4_3.l.r T5_2.r.l suffix3325 = some suffix3353 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.l.r T4_3.l.r T5_2.r.l ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix3353
  | decide +kernel

theorem ok_root_2_3_2_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.l.r T4_3.l.r T5_2.r.r suffix3353 = some suffix3354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.l.r T4_3.l.r T5_2.r.r ([7171763437743974] ++ tail) = some tail from by
      intro tail
      rfl) suffix3354
  | decide +kernel

theorem ok_root_2_3_2_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.l.l T4_3.l.l T5_2.r.l suffix3354 = some suffix3385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.l.l T4_3.l.l T5_2.r.l ([0, 883, 883, 883, 883, 883, 883, 883, 883, 1, 883, 883, 1, 1, 163, 883, 883, 883, 883, 883, 883, 883, 883, 883, 1, 7940391020179078, 883, 1, 610223700677783030, 883, 883] ++ tail) = some tail from by
      intro tail
      rfl) suffix3385
  | decide +kernel

theorem ok_root_2_3_2_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.l.l T4_3.l.l T5_2.r.r suffix3385 = some suffix3386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.l.l T4_3.l.l T5_2.r.r ([583482929351056430] ++ tail) = some tail from by
      intro tail
      rfl) suffix3386
  | decide +kernel

theorem ok_root_2_3_2_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.l.l T4_3.l.r T5_2.r.l suffix3386 = some suffix3419 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.l.l T4_3.l.r T5_2.r.l ([0, 883, 883, 883, 883, 163, 883, 163, 163, 883, 883, 883, 883, 163, 163, 163, 163, 883, 883, 883, 883, 883, 883, 163, 883, 883, 883, 883, 883, 163, 883, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix3419
  | decide +kernel

theorem ok_root_2_3_2_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.l.l T4_3.l.r T5_2.r.r suffix3419 = some suffix3452 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.l.l T4_3.l.r T5_2.r.r ([0, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883] ++ tail) = some tail from by
      intro tail
      rfl) suffix3452
  | decide +kernel

theorem ok_root_2_3_2_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.l.r T4_3.l.l T5_2.r.l suffix3452 = some suffix3485 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.l.r T4_3.l.l T5_2.r.l ([0, 1946011926245924862, 1630901195446947614, 163, 883, 17, 17, 163, 163, 1, 1, 163, 163, 1, 1720850043068977134, 163, 163, 2296844379405979406, 883, 883, 883, 17, 17, 163, 883, 1, 1253280231597756006, 163, 883, 2287837180473638910, 2045012458898206262, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix3485
  | decide +kernel

theorem ok_root_2_3_2_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.l.r T4_3.l.l T5_2.r.r suffix3485 = some suffix3486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.l.r T4_3.l.l T5_2.r.r ([1532305109855354094] ++ tail) = some tail from by
      intro tail
      rfl) suffix3486
  | decide +kernel

theorem ok_root_2_3_2_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.l.r T4_3.l.r T5_2.r.l suffix3486 = some suffix3519 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.l.r T4_3.l.r T5_2.r.l ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix3519
  | decide +kernel

theorem ok_root_2_3_2_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.l.r T4_3.l.r T5_2.r.r suffix3519 = some suffix3552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.l.r T4_3.l.r T5_2.r.r ([0, 883, 883, 163, 355, 163, 355, 163, 355, 163, 883, 163, 883, 163, 883, 163, 163, 883, 883, 883, 883, 883, 883, 163, 355, 883, 883, 163, 883, 163, 883, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix3552
  | decide +kernel

theorem ok_root_2_3_2_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.l.l T4_3.l.l T5_2.r.l suffix3552 = some suffix3553 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.l.l T4_3.l.l T5_2.r.l ([160293618175856638] ++ tail) = some tail from by
      intro tail
      rfl) suffix3553
  | decide +kernel

theorem ok_root_2_3_2_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.l.l T4_3.l.l T5_2.r.r suffix3553 = some suffix3554 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.l.l T4_3.l.l T5_2.r.r ([7470769410997734] ++ tail) = some tail from by
      intro tail
      rfl) suffix3554
  | decide +kernel

theorem ok_root_2_3_2_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.l.l T4_3.l.r T5_2.r.l suffix3554 = some suffix3555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.l.l T4_3.l.r T5_2.r.l ([7913419162398438] ++ tail) = some tail from by
      intro tail
      rfl) suffix3555
  | decide +kernel

theorem ok_root_2_3_2_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.l.l T4_3.l.r T5_2.r.r suffix3555 = some suffix3556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.l.l T4_3.l.r T5_2.r.r ([7966967737601150] ++ tail) = some tail from by
      intro tail
      rfl) suffix3556
  | decide +kernel

theorem ok_root_2_3_2_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.l.r T4_3.l.l T5_2.r.l suffix3556 = some suffix3583 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.l.r T4_3.l.l T5_2.r.l ([0, 1, 1, 163, 163, 1, 1, 163, 163, 163, 1, 163, 163, 1, 1, 163, 286026040472645630, 1, 1, 163, 163, 1, 1, 1, 1, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix3583
  | decide +kernel

theorem ok_root_2_3_2_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.l.r T4_3.l.l T5_2.r.r suffix3583 = some suffix3584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.l.r T4_3.l.l T5_2.r.r ([601014182693596862] ++ tail) = some tail from by
      intro tail
      rfl) suffix3584
  | decide +kernel

theorem ok_root_2_3_2_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.l.r T4_3.l.r T5_2.r.l suffix3584 = some suffix3617 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.l.r T4_3.l.r T5_2.r.l ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix3617
  | decide +kernel

theorem ok_root_2_3_2_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.l.r T4_3.l.r T5_2.r.r suffix3617 = some suffix3650 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.l.r T4_3.l.r T5_2.r.r ([0, 163, 70644695833758974, 163, 883, 163, 538386112044592430, 163, 163, 163, 7664524109507910, 163, 7888421157211334, 163, 25318759202442830, 163, 163, 163, 883, 163, 883, 163, 883, 163, 163, 7664335332134342, 61795680224648318, 163, 8064282553015266, 163, 511654544832138326, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix3650
  | decide +kernel

theorem ok_root_2_3_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_3.l.v).add T5_2.r.v) T1_6.r T2_11.r T3_2.l T4_3.l T5_2.r suffix3136 = some suffix3650 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_11.r T3_2.l T4_3.l T5_2.r suffix3137 = some suffix3650
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3354)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3319)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3221)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3162)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3161)
            · exact ok_root_2_3_2_b25_b0
            · exact ok_root_2_3_2_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3194)
            · exact ok_root_2_3_2_b25_b2
            · exact ok_root_2_3_2_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3253)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3252)
            · exact ok_root_2_3_2_b25_b4
            · exact ok_root_2_3_2_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3286)
            · exact ok_root_2_3_2_b25_b6
            · exact ok_root_2_3_2_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3323)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3321)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3320)
            · exact ok_root_2_3_2_b25_b8
            · exact ok_root_2_3_2_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3322)
            · exact ok_root_2_3_2_b25_b10
            · exact ok_root_2_3_2_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3324)
            · exact ok_root_2_3_2_b25_b12
            · exact ok_root_2_3_2_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3353)
            · exact ok_root_2_3_2_b25_b14
            · exact ok_root_2_3_2_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3552)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3452)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3386)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3385)
            · exact ok_root_2_3_2_b25_b16
            · exact ok_root_2_3_2_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3419)
            · exact ok_root_2_3_2_b25_b18
            · exact ok_root_2_3_2_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3486)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3485)
            · exact ok_root_2_3_2_b25_b20
            · exact ok_root_2_3_2_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3519)
            · exact ok_root_2_3_2_b25_b22
            · exact ok_root_2_3_2_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3556)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3554)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3553)
            · exact ok_root_2_3_2_b25_b24
            · exact ok_root_2_3_2_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3555)
            · exact ok_root_2_3_2_b25_b26
            · exact ok_root_2_3_2_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3584)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3583)
            · exact ok_root_2_3_2_b25_b28
            · exact ok_root_2_3_2_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3617)
            · exact ok_root_2_3_2_b25_b30
            · exact ok_root_2_3_2_b25_b31

theorem ok_root_2_3_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.r T2_11.r T3_2.l T4_3.r T5_2.l suffix3650 = some suffix3666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.r T2_11.r T3_2.l T4_3.r T5_2.l ([0, 1399247302061383110, 2506034338005523798, 2145790339800112638, 2263454989123140662, 494406595775143934, 1380644677446803358, 1516270790042066534, 13, 13, 2677416512776190890, 2686977728075557106, 13, 13, 1678145023641911094, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3666
  | decide +kernel

theorem ok_root_2_3_2_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.l.l T4_3.r.l T5_2.r.l suffix3667 = some suffix3689 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.l.l T4_3.r.l T5_2.r.l ([0, 134804531963346710, 1403, 163, 883, 1088960868810857870, 1403, 163, 163, 8519668126842590, 883, 883, 883, 163, 163, 163, 883, 883, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix3689
  | decide +kernel

theorem ok_root_2_3_2_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.l.l T4_3.r.l T5_2.r.r suffix3689 = some suffix3715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.l.l T4_3.r.l T5_2.r.r ([0, 883, 1403, 1403, 883, 1403, 1403, 1403, 21, 1403, 1403, 1403, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 1403] ++ tail) = some tail from by
      intro tail
      rfl) suffix3715
  | decide +kernel

theorem ok_root_2_3_2_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.l.l T4_3.r.r T5_2.r.l suffix3715 = some suffix3716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.l.l T4_3.r.r T5_2.r.l ([1273555530393611002] ++ tail) = some tail from by
      intro tail
      rfl) suffix3716
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_11
