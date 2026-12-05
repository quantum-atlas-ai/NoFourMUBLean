import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell07_08.Part005

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_10_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.l.v).add T4_10.r.v).add T5_0.l.v) T1_7.r T2_8.r T3_1.l T4_10.r T5_0.l suffix7425 = some suffix7425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.l.v).add T4_10.r.v).add T5_0.l.v) T1_7.r T2_8.r T3_1.l T4_10.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7425
  | decide +kernel

theorem ok_root_1_10_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.l.v).add T4_10.r.v).add T5_0.r.v) T1_7.r T2_8.r T3_1.l T4_10.r T5_0.r suffix7425 = some suffix7440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.l.v).add T4_10.r.v).add T5_0.r.v) T1_7.r T2_8.r T3_1.l T4_10.r T5_0.r ([0, 1983008810270781222, 0, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 2190825302889754358, 1613322652890976254] ++ tail) = some tail from by
      intro tail
      rfl) suffix7440
  | decide +kernel

theorem ok_root_1_10_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.l.v).add T5_0.l.v) T1_7.r T2_8.r T3_1.r T4_10.l T5_0.l suffix7440 = some suffix7441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.l.v).add T5_0.l.v) T1_7.r T2_8.r T3_1.r T4_10.l T5_0.l ([2982746931169931262] ++ tail) = some tail from by
      intro tail
      rfl) suffix7441
  | decide +kernel

theorem ok_root_1_10_0_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.r.l T2_8.r.l T3_1.r.l T4_10.l.l T5_0.r.l suffix7442 = some suffix7462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.r.l T2_8.r.l T3_1.r.l T4_10.l.l T5_0.r.l ([0, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix7462
  | decide +kernel

theorem ok_root_1_10_0_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.r.l T2_8.r.l T3_1.r.l T4_10.l.l T5_0.r.r suffix7462 = some suffix7495 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.r.l T2_8.r.l T3_1.r.l T4_10.l.l T5_0.r.r ([0, 399, 315, 315, 315, 399, 399, 399, 315, 399, 399, 399, 315, 399, 399, 399, 315, 399, 399, 399, 315, 399, 399, 399, 315, 399, 399, 399, 315, 399, 399, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix7495
  | decide +kernel

theorem ok_root_1_10_0_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.r.l T2_8.r.l T3_1.r.l T4_10.l.r T5_0.r.l suffix7495 = some suffix7514 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.r.l T2_8.r.l T3_1.r.l T4_10.l.r T5_0.r.l ([0, 399, 399, 2333002478931628030, 399, 399, 3305728810539818406, 3459203092870864046, 399, 2251806019239022366, 399, 399, 399, 2486397510567923710, 399, 399, 399, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix7514
  | decide +kernel

theorem ok_root_1_10_0_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.r.l T2_8.r.l T3_1.r.l T4_10.l.r T5_0.r.r suffix7514 = some suffix7547 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.r.l T2_8.r.l T3_1.r.l T4_10.l.r T5_0.r.r ([0, 315, 315, 315, 315, 399, 315, 315, 315, 315, 315, 315, 315, 399, 315, 399, 315, 315, 315, 315, 315, 399, 315, 399, 315, 315, 315, 315, 315, 399, 315, 399, 315] ++ tail) = some tail from by
      intro tail
      rfl) suffix7547
  | decide +kernel

theorem ok_root_1_10_0_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.r.l T2_8.r.l T3_1.r.r T4_10.l.l T5_0.r.l suffix7547 = some suffix7548 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.r.l T2_8.r.l T3_1.r.r T4_10.l.l T5_0.r.l ([3518774606657755778] ++ tail) = some tail from by
      intro tail
      rfl) suffix7548
  | decide +kernel

theorem ok_root_1_10_0_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.r.l T2_8.r.l T3_1.r.r T4_10.l.l T5_0.r.r suffix7548 = some suffix7580 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.r.l T2_8.r.l T3_1.r.r T4_10.l.l T5_0.r.r ([0, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix7580
  | decide +kernel

theorem ok_root_1_10_0_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.r.l T2_8.r.l T3_1.r.r T4_10.l.r T5_0.r.l suffix7580 = some suffix7581 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.r.l T2_8.r.l T3_1.r.r T4_10.l.r T5_0.r.l ([3599654716272810770] ++ tail) = some tail from by
      intro tail
      rfl) suffix7581
  | decide +kernel

theorem ok_root_1_10_0_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.r.l T2_8.r.l T3_1.r.r T4_10.l.r T5_0.r.r suffix7581 = some suffix7614 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.r.l T2_8.r.l T3_1.r.r T4_10.l.r T5_0.r.r ([0, 399, 399, 399, 315, 399, 399, 579, 399, 399, 399, 399, 315, 399, 399, 399, 399, 399, 399, 399, 315, 399, 399, 399, 399, 399, 399, 399, 315, 399, 399, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix7614
  | decide +kernel

theorem ok_root_1_10_0_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.r.l T2_8.r.r T3_1.r.l T4_10.l.l T5_0.r.l suffix7614 = some suffix7615 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.r.l T2_8.r.r T3_1.r.l T4_10.l.l T5_0.r.l ([2990440922640031630] ++ tail) = some tail from by
      intro tail
      rfl) suffix7615
  | decide +kernel

theorem ok_root_1_10_0_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.r.l T2_8.r.r T3_1.r.l T4_10.l.l T5_0.r.r suffix7615 = some suffix7642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.r.l T2_8.r.r T3_1.r.l T4_10.l.l T5_0.r.r ([0, 399, 399, 399, 315, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix7642
  | decide +kernel

theorem ok_root_1_10_0_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.r.l T2_8.r.r T3_1.r.l T4_10.l.r T5_0.r.l suffix7642 = some suffix7643 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.r.l T2_8.r.r T3_1.r.l T4_10.l.r T5_0.r.l ([2990396821673000798] ++ tail) = some tail from by
      intro tail
      rfl) suffix7643
  | decide +kernel

theorem ok_root_1_10_0_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.r.l T2_8.r.r T3_1.r.l T4_10.l.r T5_0.r.r suffix7643 = some suffix7674 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.r.l T2_8.r.r T3_1.r.l T4_10.l.r T5_0.r.r ([0, 399, 315, 399, 315, 399, 315, 399, 315, 399, 399, 2170741303339773518, 315, 399, 399, 399, 399, 399, 315, 399, 315, 399, 315, 399, 315, 399, 315, 399, 399, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix7674
  | decide +kernel

theorem ok_root_1_10_0_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.r.l T2_8.r.r T3_1.r.r T4_10.l.l T5_0.r.l suffix7674 = some suffix7675 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.r.l T2_8.r.r T3_1.r.r T4_10.l.l T5_0.r.l ([3405766784668670810] ++ tail) = some tail from by
      intro tail
      rfl) suffix7675
  | decide +kernel

theorem ok_root_1_10_0_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.r.l T2_8.r.r T3_1.r.r T4_10.l.l T5_0.r.r suffix7675 = some suffix7676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.r.l T2_8.r.r T3_1.r.r T4_10.l.l T5_0.r.r ([3464599538554116738] ++ tail) = some tail from by
      intro tail
      rfl) suffix7676
  | decide +kernel

theorem ok_root_1_10_0_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.r.l T2_8.r.r T3_1.r.r T4_10.l.r T5_0.r.l suffix7676 = some suffix7677 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.r.l T2_8.r.r T3_1.r.r T4_10.l.r T5_0.r.l ([3473048143136824322] ++ tail) = some tail from by
      intro tail
      rfl) suffix7677
  | decide +kernel

theorem ok_root_1_10_0_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.r.l T2_8.r.r T3_1.r.r T4_10.l.r T5_0.r.r suffix7677 = some suffix7678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.r.l T2_8.r.r T3_1.r.r T4_10.l.r T5_0.r.r ([3554438477519002410] ++ tail) = some tail from by
      intro tail
      rfl) suffix7678
  | decide +kernel

theorem ok_root_1_10_0_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.r.r T2_8.r.l T3_1.r.l T4_10.l.l T5_0.r.l suffix7678 = some suffix7679 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.r.r T2_8.r.l T3_1.r.l T4_10.l.l T5_0.r.l ([3379346800010861862] ++ tail) = some tail from by
      intro tail
      rfl) suffix7679
  | decide +kernel

theorem ok_root_1_10_0_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.r.r T2_8.r.l T3_1.r.l T4_10.l.l T5_0.r.r suffix7679 = some suffix7700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.r.r T2_8.r.l T3_1.r.l T4_10.l.l T5_0.r.r ([0, 399, 399, 399, 315, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix7700
  | decide +kernel

theorem ok_root_1_10_0_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.r.r T2_8.r.l T3_1.r.l T4_10.l.r T5_0.r.l suffix7700 = some suffix7701 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.r.r T2_8.r.l T3_1.r.l T4_10.l.r T5_0.r.l ([3554758297938566814] ++ tail) = some tail from by
      intro tail
      rfl) suffix7701
  | decide +kernel

theorem ok_root_1_10_0_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.r.r T2_8.r.l T3_1.r.l T4_10.l.r T5_0.r.r suffix7701 = some suffix7718 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.r.r T2_8.r.l T3_1.r.l T4_10.l.r T5_0.r.r ([0, 399, 315, 315, 399, 315, 399, 315, 399, 315, 315, 399, 315, 399, 315, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix7718
  | decide +kernel

theorem ok_root_1_10_0_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.r.r T2_8.r.l T3_1.r.r T4_10.l.l T5_0.r.l suffix7718 = some suffix7719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.r.r T2_8.r.l T3_1.r.r T4_10.l.l T5_0.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7719
  | decide +kernel

theorem ok_root_1_10_0_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.r.r T2_8.r.l T3_1.r.r T4_10.l.l T5_0.r.r suffix7719 = some suffix7720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.r.r T2_8.r.l T3_1.r.r T4_10.l.l T5_0.r.r ([3600340776883591626] ++ tail) = some tail from by
      intro tail
      rfl) suffix7720
  | decide +kernel

theorem ok_root_1_10_0_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.r.r T2_8.r.l T3_1.r.r T4_10.l.r T5_0.r.l suffix7720 = some suffix7721 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.r.r T2_8.r.l T3_1.r.r T4_10.l.r T5_0.r.l ([3563951271457069818] ++ tail) = some tail from by
      intro tail
      rfl) suffix7721
  | decide +kernel

theorem ok_root_1_10_0_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.r.r T2_8.r.l T3_1.r.r T4_10.l.r T5_0.r.r suffix7721 = some suffix7722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.r.r T2_8.r.l T3_1.r.r T4_10.l.r T5_0.r.r ([3699323254444399178] ++ tail) = some tail from by
      intro tail
      rfl) suffix7722
  | decide +kernel

theorem ok_root_1_10_0_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.r.r T2_8.r.r T3_1.r.l T4_10.l.l T5_0.r.l suffix7722 = some suffix7722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.r.r T2_8.r.r T3_1.r.l T4_10.l.l T5_0.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7722
  | decide +kernel

theorem ok_root_1_10_0_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.r.r T2_8.r.r T3_1.r.l T4_10.l.l T5_0.r.r suffix7722 = some suffix7723 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.r.r T2_8.r.r T3_1.r.l T4_10.l.l T5_0.r.r ([3126925559230111062] ++ tail) = some tail from by
      intro tail
      rfl) suffix7723
  | decide +kernel

theorem ok_root_1_10_0_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.r.r T2_8.r.r T3_1.r.l T4_10.l.r T5_0.r.l suffix7723 = some suffix7723 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.r.r T2_8.r.r T3_1.r.l T4_10.l.r T5_0.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7723
  | decide +kernel

theorem ok_root_1_10_0_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.r.r T2_8.r.r T3_1.r.l T4_10.l.r T5_0.r.r suffix7723 = some suffix7724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.r.r T2_8.r.r T3_1.r.l T4_10.l.r T5_0.r.r ([3315755574372605638] ++ tail) = some tail from by
      intro tail
      rfl) suffix7724
  | decide +kernel

theorem ok_root_1_10_0_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.r.r T2_8.r.r T3_1.r.r T4_10.l.l T5_0.r.l suffix7724 = some suffix7724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.r.r T2_8.r.r T3_1.r.r T4_10.l.l T5_0.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7724
  | decide +kernel

theorem ok_root_1_10_0_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.r.r T2_8.r.r T3_1.r.r T4_10.l.l T5_0.r.r suffix7724 = some suffix7725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.r.r T2_8.r.r T3_1.r.r T4_10.l.l T5_0.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7725
  | decide +kernel

theorem ok_root_1_10_0_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.r.r T2_8.r.r T3_1.r.r T4_10.l.r T5_0.r.l suffix7725 = some suffix7725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.r.r T2_8.r.r T3_1.r.r T4_10.l.r T5_0.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7725
  | decide +kernel

theorem ok_root_1_10_0_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.r.r T2_8.r.r T3_1.r.r T4_10.l.r T5_0.r.r suffix7725 = some suffix7726 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.r.r T2_8.r.r T3_1.r.r T4_10.l.r T5_0.r.r ([3536762616745564946] ++ tail) = some tail from by
      intro tail
      rfl) suffix7726
  | decide +kernel

theorem ok_root_1_10_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.l.v).add T5_0.r.v) T1_7.r T2_8.r T3_1.r T4_10.l T5_0.r suffix7441 = some suffix7726 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.r T2_8.r T3_1.r T4_10.l T5_0.r suffix7442 = some suffix7726
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7678)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7614)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7547)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7495)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7462)
            · exact ok_root_1_10_0_b29_b0
            · exact ok_root_1_10_0_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7514)
            · exact ok_root_1_10_0_b29_b2
            · exact ok_root_1_10_0_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7580)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7548)
            · exact ok_root_1_10_0_b29_b4
            · exact ok_root_1_10_0_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7581)
            · exact ok_root_1_10_0_b29_b6
            · exact ok_root_1_10_0_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7674)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7642)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7615)
            · exact ok_root_1_10_0_b29_b8
            · exact ok_root_1_10_0_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7643)
            · exact ok_root_1_10_0_b29_b10
            · exact ok_root_1_10_0_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7676)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7675)
            · exact ok_root_1_10_0_b29_b12
            · exact ok_root_1_10_0_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7677)
            · exact ok_root_1_10_0_b29_b14
            · exact ok_root_1_10_0_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7722)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7718)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7700)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7679)
            · exact ok_root_1_10_0_b29_b16
            · exact ok_root_1_10_0_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7701)
            · exact ok_root_1_10_0_b29_b18
            · exact ok_root_1_10_0_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7720)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7719)
            · exact ok_root_1_10_0_b29_b20
            · exact ok_root_1_10_0_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7721)
            · exact ok_root_1_10_0_b29_b22
            · exact ok_root_1_10_0_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7724)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7723)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7722)
            · exact ok_root_1_10_0_b29_b24
            · exact ok_root_1_10_0_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7723)
            · exact ok_root_1_10_0_b29_b26
            · exact ok_root_1_10_0_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7725)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7724)
            · exact ok_root_1_10_0_b29_b28
            · exact ok_root_1_10_0_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7725)
            · exact ok_root_1_10_0_b29_b30
            · exact ok_root_1_10_0_b29_b31

theorem ok_root_1_10_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_0.l.v) T1_7.r T2_8.r T3_1.r T4_10.r T5_0.l suffix7726 = some suffix7727 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_0.l.v) T1_7.r T2_8.r T3_1.r T4_10.r T5_0.l ([4255916511203672062] ++ tail) = some tail from by
      intro tail
      rfl) suffix7727
  | decide +kernel

theorem ok_root_1_10_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_0.r.v) T1_7.r T2_8.r T3_1.r T4_10.r T5_0.r suffix7727 = some suffix7830 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_0.r.v) T1_7.r T2_8.r T3_1.r T4_10.r T5_0.r ([0, 3481746207784001534, 0, 315, 315, 4603976248251576254, 315, 1571, 315, 835, 315, 315, 315, 2269820125548310510, 315, 3440836816465304926, 315, 3395721586635021750, 315, 315, 315, 315, 4609012329706716902, 315, 315, 315, 315, 315, 3463627441770077486, 315, 3472467480922824142, 315, 4608374822926282338, 3680504039562288066, 0, 3734692778588772802, 315, 835, 835, 3725852790933690658, 3870196763117754450, 21, 3599175660133685962, 315, 3599087716383333122, 547, 3644519631139379666, 3761811193497393442, 3635459689686243826, 3761776034878331194, 3725817486277351874, 315, 3924283870198896882, 3716933543960516898, 3852243911439292522, 21, 3599325167844596402, 315, 3599246020187265778, 315, 3635604782212716994, 399, 3743840792557394242, 0, 835, 835, 3752716093416806746, 3752614792301386322, 2981389519125520158, 0, 2206770005793967830, 315, 2197762746359459542, 315, 3071462181813263718, 315, 2999404510449286518, 315, 2170741268946562638, 315, 2161733957980786350, 2837274795161894214, 3008411684030659910, 2783231539487251790, 2945361220502969686, 2269820331840778070, 315, 315, 3170541425112890814, 315, 315, 315, 315, 3017418831687073190, 3269655113371582462, 3544780324674215110, 3662261032937593826, 3788001234145778902, 4059680450245828470, 3798305723381717738, 3482107156524851198, 3626641120898849730, 3734494449724562582] ++ tail) = some tail from by
      intro tail
      rfl) suffix7830
  | decide +kernel

theorem ok_root_1_10_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_8.v).add T3_1.v).add T4_10.v).add T5_0.v) T1_7 T2_8 T3_1 T4_10 T5_0 suffix3137 = some suffix7830 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_8 T3_1 T4_10 T5_0 suffix3138 = some suffix7830
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6860)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5337)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3927)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3785)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3270)
            · exact ok_root_1_10_0_b0
            · exact ok_root_1_10_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3788)
            · exact ok_root_1_10_0_b2
            · exact ok_root_1_10_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5066)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4160)
            · exact ok_root_1_10_0_b4
            · exact ok_root_1_10_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5079)
            · exact ok_root_1_10_0_b6
            · exact ok_root_1_10_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5895)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5745)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5344)
            · exact ok_root_1_10_0_b8
            · exact ok_root_1_10_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5746)
            · exact ok_root_1_10_0_b10
            · exact ok_root_1_10_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6504)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5904)
            · exact ok_root_1_10_0_b12
            · exact ok_root_1_10_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6509)
            · exact ok_root_1_10_0_b14
            · exact ok_root_1_10_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7310)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6992)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6983)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6863)
            · exact ok_root_1_10_0_b16
            · exact ok_root_1_10_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6983)
            · exact ok_root_1_10_0_b18
            · exact ok_root_1_10_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7274)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6999)
            · exact ok_root_1_10_0_b20
            · exact ok_root_1_10_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7275)
            · exact ok_root_1_10_0_b22
            · exact ok_root_1_10_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7440)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7425)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7311)
            · exact ok_root_1_10_0_b24
            · exact ok_root_1_10_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7425)
            · exact ok_root_1_10_0_b26
            · exact ok_root_1_10_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7726)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7441)
            · exact ok_root_1_10_0_b28
            · exact ok_root_1_10_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7727)
            · exact ok_root_1_10_0_b30
            · exact ok_root_1_10_0_b31

theorem ok_root_1_10_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_1.l.v) T1_7.l T2_8.l T3_1.l T4_10.l T5_1.l suffix7831 = some suffix7988 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_1.l.v) T1_7.l T2_8.l T3_1.l T4_10.l T5_1.l ([0, 873211018191303930, 1193001732787926346, 1472674115918672182, 1805941157926654078, 1877998081874489806, 2166229161981038886, 404414419146110618, 494900295680128282, 737663130338850546, 864239427965154658, 0, 547, 909468921298416622, 315, 547, 547, 547, 547, 547, 547, 547, 315, 547, 547, 547, 547, 547, 315, 315, 315, 315, 315, 1553739209544159806, 315, 315, 315, 315, 315, 127, 315, 315, 315, 315, 1044832683743441214, 0, 315, 547, 547, 547, 547, 547, 547, 547, 315, 315, 315, 547, 315, 547, 547, 547, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 1535725076878340574, 945549674629035570, 1292379570531464858, 1778918666968486854, 2013106542965215910, 2139206636654793826, 2346372957845336910, 467763468540311482, 549224635187590706, 828060148537751594, 945611744863057554, 0, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 1400616847865787302, 0, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 1850976835785405522] ++ tail) = some tail from by
      intro tail
      rfl) suffix7988
  | decide +kernel

theorem ok_root_1_10_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_1.r.v) T1_7.l T2_8.l T3_1.l T4_10.l T5_1.r suffix7988 = some suffix7989 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_1.r.v) T1_7.l T2_8.l T3_1.l T4_10.l T5_1.r ([1643565863996535614] ++ tail) = some tail from by
      intro tail
      rfl) suffix7989
  | decide +kernel

theorem ok_root_1_10_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_1.l.v) T1_7.l T2_8.l T3_1.l T4_10.r T5_1.l suffix7989 = some suffix8070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_1.l.v) T1_7.l T2_8.l T3_1.l T4_10.r T5_1.l ([0, 1499246455569774002, 2238286034380952174, 1079892669678745450, 1229066173090362826, 1372521023370426354, 0, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 315, 315, 547, 315, 315, 547, 547, 315, 315, 547, 547, 315, 315, 547, 547, 2021999547025994470, 0, 5, 547, 547, 1107002073771145082, 547, 547, 9, 2463465800749004058, 1183826866381781178, 9, 0, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 2273998644219966850, 3920274344809949558, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix8070
  | decide +kernel

theorem ok_root_1_10_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_1.r.v) T1_7.l T2_8.l T3_1.l T4_10.r T5_1.r suffix8070 = some suffix8071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_1.r.v) T1_7.l T2_8.l T3_1.l T4_10.r T5_1.r ([2579219429957846826] ++ tail) = some tail from by
      intro tail
      rfl) suffix8071
  | decide +kernel

theorem ok_root_1_10_1_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_10.l.l T5_1.l.l suffix8072 = some suffix8073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_10.l.l T5_1.l.l ([2796126738548596742] ++ tail) = some tail from by
      intro tail
      rfl) suffix8073
  | decide +kernel

theorem ok_root_1_10_1_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_10.l.l T5_1.l.r suffix8073 = some suffix8074 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_10.l.l T5_1.l.r ([2796126944501514246] ++ tail) = some tail from by
      intro tail
      rfl) suffix8074
  | decide +kernel

theorem ok_root_1_10_1_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_10.l.r T5_1.l.l suffix8074 = some suffix8075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_10.l.r T5_1.l.l ([3147530731537416198] ++ tail) = some tail from by
      intro tail
      rfl) suffix8075
  | decide +kernel

theorem ok_root_1_10_1_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_10.l.r T5_1.l.r suffix8075 = some suffix8076 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_10.l.r T5_1.l.r ([3084498152094023686] ++ tail) = some tail from by
      intro tail
      rfl) suffix8076
  | decide +kernel

theorem ok_root_1_10_1_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_10.l.l T5_1.l.l suffix8076 = some suffix8077 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_10.l.l T5_1.l.l ([3772832628463747078] ++ tail) = some tail from by
      intro tail
      rfl) suffix8077
  | decide +kernel

theorem ok_root_1_10_1_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_10.l.l T5_1.l.r suffix8077 = some suffix8077 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_10.l.l T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8077
  | decide +kernel

theorem ok_root_1_10_1_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_10.l.r T5_1.l.l suffix8077 = some suffix8078 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_10.l.r T5_1.l.l ([4088128771374497798] ++ tail) = some tail from by
      intro tail
      rfl) suffix8078
  | decide +kernel

theorem ok_root_1_10_1_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_10.l.r T5_1.l.r suffix8078 = some suffix8078 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_10.l.r T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8078
  | decide +kernel

theorem ok_root_1_10_1_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_10.l.l T5_1.l.l suffix8078 = some suffix8111 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_10.l.l T5_1.l.l ([0, 547, 547, 547, 547, 547, 1, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 579, 315, 547, 579, 579, 547, 547, 547, 547, 315, 315, 547, 547, 547, 547] ++ tail) = some tail from by
      intro tail
      rfl) suffix8111
  | decide +kernel

theorem ok_root_1_10_1_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_10.l.l T5_1.l.r suffix8111 = some suffix8112 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_10.l.l T5_1.l.r ([2561913538916966406] ++ tail) = some tail from by
      intro tail
      rfl) suffix8112
  | decide +kernel

theorem ok_root_1_10_1_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_10.l.r T5_1.l.l suffix8112 = some suffix8145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_10.l.r T5_1.l.l ([0, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 315, 315, 315, 315, 547, 547, 547, 547, 315, 315, 315, 315, 547, 547, 547, 547] ++ tail) = some tail from by
      intro tail
      rfl) suffix8145
  | decide +kernel

theorem ok_root_1_10_1_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_10.l.r T5_1.l.r suffix8145 = some suffix8146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_10.l.r T5_1.l.r ([2967369583551913990] ++ tail) = some tail from by
      intro tail
      rfl) suffix8146
  | decide +kernel

theorem ok_root_1_10_1_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_10.l.l T5_1.l.l suffix8146 = some suffix8171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_10.l.l T5_1.l.l ([0, 579, 547, 547, 579, 1, 547, 547, 1, 4456360035118748614, 1, 579, 579, 547, 579, 579, 579, 579, 579, 547, 547, 579, 1, 579, 579] ++ tail) = some tail from by
      intro tail
      rfl) suffix8171
  | decide +kernel

theorem ok_root_1_10_1_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_10.l.l T5_1.l.r suffix8171 = some suffix8172 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_10.l.l T5_1.l.r ([3682716870149234694] ++ tail) = some tail from by
      intro tail
      rfl) suffix8172
  | decide +kernel

theorem ok_root_1_10_1_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_10.l.r T5_1.l.l suffix8172 = some suffix8203 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_10.l.r T5_1.l.l ([0, 547, 547, 547, 547, 1, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 579, 579, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547] ++ tail) = some tail from by
      intro tail
      rfl) suffix8203
  | decide +kernel

theorem ok_root_1_10_1_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_10.l.r T5_1.l.r suffix8203 = some suffix8204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_10.l.r T5_1.l.r ([4043049043626295302] ++ tail) = some tail from by
      intro tail
      rfl) suffix8204
  | decide +kernel

theorem ok_root_1_10_1_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.r T2_8.l.l T3_1.r.l T4_10.l.l T5_1.l.l suffix8204 = some suffix8205 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.r T2_8.l.l T3_1.r.l T4_10.l.l T5_1.l.l ([3292129601473667214] ++ tail) = some tail from by
      intro tail
      rfl) suffix8205
  | decide +kernel

theorem ok_root_1_10_1_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.r T2_8.l.l T3_1.r.l T4_10.l.l T5_1.l.r suffix8205 = some suffix8206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.r T2_8.l.l T3_1.r.l T4_10.l.l T5_1.l.r ([3174957172557987846] ++ tail) = some tail from by
      intro tail
      rfl) suffix8206
  | decide +kernel

theorem ok_root_1_10_1_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.r T2_8.l.l T3_1.r.l T4_10.l.r T5_1.l.l suffix8206 = some suffix8207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.r T2_8.l.l T3_1.r.l T4_10.l.r T5_1.l.l ([3503631649166549486] ++ tail) = some tail from by
      intro tail
      rfl) suffix8207
  | decide +kernel

theorem ok_root_1_10_1_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.r T2_8.l.l T3_1.r.l T4_10.l.r T5_1.l.r suffix8207 = some suffix8208 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.r T2_8.l.l T3_1.r.l T4_10.l.r T5_1.l.r ([3300811611138507190] ++ tail) = some tail from by
      intro tail
      rfl) suffix8208
  | decide +kernel

theorem ok_root_1_10_1_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.r T2_8.l.l T3_1.r.r T4_10.l.l T5_1.l.l suffix8208 = some suffix8209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.r T2_8.l.l T3_1.r.r T4_10.l.l T5_1.l.l ([4610885295280746526] ++ tail) = some tail from by
      intro tail
      rfl) suffix8209
  | decide +kernel

theorem ok_root_1_10_1_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.r T2_8.l.l T3_1.r.r T4_10.l.l T5_1.l.r suffix8209 = some suffix8209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.r T2_8.l.l T3_1.r.r T4_10.l.l T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8209
  | decide +kernel

theorem ok_root_1_10_1_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.r T2_8.l.l T3_1.r.r T4_10.l.r T5_1.l.l suffix8209 = some suffix8210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.r T2_8.l.l T3_1.r.r T4_10.l.r T5_1.l.l ([4610762063735329142] ++ tail) = some tail from by
      intro tail
      rfl) suffix8210
  | decide +kernel

theorem ok_root_1_10_1_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.r T2_8.l.l T3_1.r.r T4_10.l.r T5_1.l.r suffix8210 = some suffix8210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.r T2_8.l.l T3_1.r.r T4_10.l.r T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8210
  | decide +kernel

theorem ok_root_1_10_1_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.r T2_8.l.r T3_1.r.l T4_10.l.l T5_1.l.l suffix8210 = some suffix8243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.r T2_8.l.r T3_1.r.l T4_10.l.l T5_1.l.l ([0, 315, 579, 315, 315, 579, 579, 547, 579, 315, 315, 315, 315, 399, 579, 315, 315, 315, 315, 315, 315, 399, 579, 315, 315, 315, 315, 315, 315, 399, 399, 315, 315] ++ tail) = some tail from by
      intro tail
      rfl) suffix8243
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_08
