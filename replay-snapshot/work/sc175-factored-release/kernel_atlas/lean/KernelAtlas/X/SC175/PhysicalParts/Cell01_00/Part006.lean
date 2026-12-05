import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_00.Part005

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_3_10 : run_root_9_3 T5_10 suffix5405 = some suffix5406 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_10 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5406
  | decide +kernel

theorem ok_root_9_3_11 : run_root_9_3 T5_11 suffix5406 = some suffix5406 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5406
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix2984 = some suffix5406 := by
  have h12 : allH [] run_root_9_3 suffix5406 = some suffix5406 := rfl
  have h11 := prepend (f := run_root_9_3) ok_root_9_3_11 h12
  have h10 := prepend (f := run_root_9_3) ok_root_9_3_10 h11
  have h9 := prepend (f := run_root_9_3) ok_root_9_3_9 h10
  have h8 := prepend (f := run_root_9_3) ok_root_9_3_8 h9
  have h7 := prepend (f := run_root_9_3) ok_root_9_3_7 h8
  have h6 := prepend (f := run_root_9_3) ok_root_9_3_6 h7
  have h5 := prepend (f := run_root_9_3) ok_root_9_3_5 h6
  have h4 := prepend (f := run_root_9_3) ok_root_9_3_4 h5
  have h3 := prepend (f := run_root_9_3) ok_root_9_3_3 h4
  have h2 := prepend (f := run_root_9_3) ok_root_9_3_2 h3
  have h1 := prepend (f := run_root_9_3) ok_root_9_3_1 h2
  have h0 := prepend (f := run_root_9_3) ok_root_9_3_0 h1
  exact h0

noncomputable def run_root_9_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_0.v).add T3_9.v).add T4_4.v).add v.v) T1_1 T2_0 T3_9 T4_4 v

theorem ok_root_9_4_0 : run_root_9_4 T5_0 suffix5406 = some suffix5406 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_4 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5406
  | decide +kernel

theorem ok_root_9_4_1 : run_root_9_4 T5_1 suffix5406 = some suffix5406 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_4 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5406
  | decide +kernel

theorem ok_root_9_4_2 : run_root_9_4 T5_2 suffix5406 = some suffix5406 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_4 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5406
  | decide +kernel

theorem ok_root_9_4_3 : run_root_9_4 T5_3 suffix5406 = some suffix5406 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_4 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5406
  | decide +kernel

theorem ok_root_9_4_4 : run_root_9_4 T5_4 suffix5406 = some suffix5406 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_4 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5406
  | decide +kernel

theorem ok_root_9_4_5 : run_root_9_4 T5_5 suffix5406 = some suffix5406 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_4 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5406
  | decide +kernel

theorem ok_root_9_4_6 : run_root_9_4 T5_6 suffix5406 = some suffix5406 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_4 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5406
  | decide +kernel

theorem ok_root_9_4_7 : run_root_9_4 T5_7 suffix5406 = some suffix5407 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_4 T5_7 ([3278724951693721606] ++ tail) = some tail from by
      intro tail
      rfl) suffix5407
  | decide +kernel

theorem ok_root_9_4_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_4.l.v).add T5_8.l.v) T1_1.l T2_0.l T3_9.l T4_4.l T5_8.l suffix5408 = some suffix5409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_4.l.v).add T5_8.l.v) T1_1.l T2_0.l T3_9.l T4_4.l T5_8.l ([4355041067261829126] ++ tail) = some tail from by
      intro tail
      rfl) suffix5409
  | decide +kernel

theorem ok_root_9_4_8_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_4.l.l T5_8.r.l suffix5410 = some suffix5443 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_4.l.l T5_8.r.l ([0, 783, 155, 783, 783, 783, 783, 783, 783, 227, 227, 783, 783, 227, 227, 783, 227, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 227, 783, 783] ++ tail) = some tail from by
      intro tail
      rfl) suffix5443
  | decide +kernel

theorem ok_root_9_4_8_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_4.l.l T5_8.r.r suffix5443 = some suffix5476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_4.l.l T5_8.r.r ([0, 155, 155, 155, 155, 155, 155, 783, 155, 155, 155, 155, 155, 155, 155, 783, 155, 155, 155, 155, 155, 155, 155, 783, 155, 155, 155, 783, 155, 783, 155, 783, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix5476
  | decide +kernel

theorem ok_root_9_4_8_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_4.l.r T5_8.r.l suffix5476 = some suffix5477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_4.l.r T5_8.r.l ([4392146345661169670] ++ tail) = some tail from by
      intro tail
      rfl) suffix5477
  | decide +kernel

theorem ok_root_9_4_8_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_4.l.r T5_8.r.r suffix5477 = some suffix5510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_4.l.r T5_8.r.r ([0, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783] ++ tail) = some tail from by
      intro tail
      rfl) suffix5510
  | decide +kernel

theorem ok_root_9_4_8_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_4.l.l T5_8.r.l suffix5510 = some suffix5543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_4.l.l T5_8.r.l ([0, 783, 783, 783, 783, 1243, 783, 1243, 783, 783, 227, 783, 783, 1243, 783, 1243, 783, 4544139097153598858, 783, 783, 783, 9, 1243, 4571160643403421026, 783, 4400024149243864418, 783, 783, 783, 1243, 783, 1243, 783] ++ tail) = some tail from by
      intro tail
      rfl) suffix5543
  | decide +kernel

theorem ok_root_9_4_8_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_4.l.l T5_8.r.r suffix5543 = some suffix5576 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_4.l.l T5_8.r.r ([0, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783] ++ tail) = some tail from by
      intro tail
      rfl) suffix5576
  | decide +kernel

theorem ok_root_9_4_8_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_4.l.r T5_8.r.l suffix5576 = some suffix5577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_4.l.r T5_8.r.l ([4607391518324245206] ++ tail) = some tail from by
      intro tail
      rfl) suffix5577
  | decide +kernel

theorem ok_root_9_4_8_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_4.l.r T5_8.r.r suffix5577 = some suffix5610 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_4.l.r T5_8.r.r ([0, 783, 783, 783, 783, 783, 375, 783, 375, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783] ++ tail) = some tail from by
      intro tail
      rfl) suffix5610
  | decide +kernel

theorem ok_root_9_4_8_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_4.l.l T5_8.r.l suffix5610 = some suffix5643 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_4.l.l T5_8.r.l ([0, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 111, 227, 227, 227, 227, 227, 227, 111, 111, 227, 227, 227, 111, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix5643
  | decide +kernel

theorem ok_root_9_4_8_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_4.l.l T5_8.r.r suffix5643 = some suffix5676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_4.l.l T5_8.r.r ([0, 155, 155, 227, 155, 227, 155, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 155, 227, 155, 227, 155, 227, 227, 111, 227, 227, 227, 111, 227, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix5676
  | decide +kernel

theorem ok_root_9_4_8_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_4.l.r T5_8.r.l suffix5676 = some suffix5677 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_4.l.r T5_8.r.l ([4184897757677273094] ++ tail) = some tail from by
      intro tail
      rfl) suffix5677
  | decide +kernel

theorem ok_root_9_4_8_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_4.l.r T5_8.r.r suffix5677 = some suffix5710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_4.l.r T5_8.r.r ([0, 227, 783, 783, 783, 227, 227, 783, 783, 227, 227, 227, 783, 227, 227, 227, 227, 227, 783, 783, 783, 227, 227, 783, 783, 227, 227, 227, 227, 227, 227, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix5710
  | decide +kernel

theorem ok_root_9_4_8_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_4.l.l T5_8.r.l suffix5710 = some suffix5743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_4.l.l T5_8.r.l ([0, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix5743
  | decide +kernel

theorem ok_root_9_4_8_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_4.l.l T5_8.r.r suffix5743 = some suffix5776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_4.l.l T5_8.r.r ([0, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix5776
  | decide +kernel

theorem ok_root_9_4_8_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_4.l.r T5_8.r.l suffix5776 = some suffix5777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_4.l.r T5_8.r.l ([4562153726800060926] ++ tail) = some tail from by
      intro tail
      rfl) suffix5777
  | decide +kernel

theorem ok_root_9_4_8_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_4.l.r T5_8.r.r suffix5777 = some suffix5810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_4.l.r T5_8.r.r ([0, 227, 227, 783, 783, 227, 227, 783, 783, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 783, 227, 227, 783, 783, 227, 227, 227, 227, 227, 227, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix5810
  | decide +kernel

theorem ok_root_9_4_8_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_4.l.l T5_8.r.l suffix5810 = some suffix5841 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_4.l.l T5_8.r.l ([0, 4608643793701429294, 783, 1, 783, 4608173555087598158, 783, 4608547096841216110, 783, 4527429887348523014, 111, 1, 783, 4607998002284192230, 783, 4608397897982279686, 783, 1, 3646411574297919790, 3673538733558988806, 9, 3934237330648171022, 3889412440263606446, 111, 111, 1, 1, 4608775430489448518, 111, 1, 3898340697809952774] ++ tail) = some tail from by
      intro tail
      rfl) suffix5841
  | decide +kernel

theorem ok_root_9_4_8_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_4.l.l T5_8.r.r suffix5841 = some suffix5874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_4.l.l T5_8.r.r ([0, 155, 155, 783, 155, 783, 155, 783, 783, 783, 155, 783, 155, 783, 155, 783, 783, 2876766628658733902, 2237642509409289450, 783, 783, 3020622332342273090, 2309515385782732258, 783, 783, 111, 2066708033516078186, 783, 783, 111, 783, 783, 783] ++ tail) = some tail from by
      intro tail
      rfl) suffix5874
  | decide +kernel

theorem ok_root_9_4_8_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_4.l.r T5_8.r.l suffix5874 = some suffix5875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_4.l.r T5_8.r.l ([3690964669661224966] ++ tail) = some tail from by
      intro tail
      rfl) suffix5875
  | decide +kernel

theorem ok_root_9_4_8_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_4.l.r T5_8.r.r suffix5875 = some suffix5876 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_4.l.r T5_8.r.r ([3155981009241100398] ++ tail) = some tail from by
      intro tail
      rfl) suffix5876
  | decide +kernel

theorem ok_root_9_4_8_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_4.l.l T5_8.r.l suffix5876 = some suffix5877 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_4.l.l T5_8.r.l ([4338111234622858046] ++ tail) = some tail from by
      intro tail
      rfl) suffix5877
  | decide +kernel

theorem ok_root_9_4_8_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_4.l.l T5_8.r.r suffix5877 = some suffix5910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_4.l.l T5_8.r.r ([0, 783, 783, 783, 783, 3644961417796712386, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 3245468062645077338, 2435378681206073074, 783, 783, 9, 9, 9, 783, 3236496047745828010, 783, 783, 783, 9, 2408203152216082466, 783, 783] ++ tail) = some tail from by
      intro tail
      rfl) suffix5910
  | decide +kernel

theorem ok_root_9_4_8_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_4.l.r T5_8.r.l suffix5910 = some suffix5911 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_4.l.r T5_8.r.l ([4320808705074765830] ++ tail) = some tail from by
      intro tail
      rfl) suffix5911
  | decide +kernel

theorem ok_root_9_4_8_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_4.l.r T5_8.r.r suffix5911 = some suffix5943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_4.l.r T5_8.r.r ([0, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783] ++ tail) = some tail from by
      intro tail
      rfl) suffix5943
  | decide +kernel

theorem ok_root_9_4_8_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_4.l.l T5_8.r.l suffix5943 = some suffix5974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_4.l.l T5_8.r.l ([0, 111, 111, 1, 227, 111, 111, 227, 227, 111, 111, 227, 227, 111, 111, 227, 227, 111, 111, 1, 111, 111, 1, 3781133153073881094, 111, 111, 111, 111, 111, 227, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix5974
  | decide +kernel

theorem ok_root_9_4_8_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_4.l.l T5_8.r.r suffix5974 = some suffix6007 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_4.l.l T5_8.r.r ([0, 111, 111, 227, 783, 111, 111, 227, 227, 111, 111, 227, 227, 111, 111, 227, 227, 111, 111, 783, 783, 111, 111, 783, 783, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix6007
  | decide +kernel

theorem ok_root_9_4_8_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_4.l.r T5_8.r.l suffix6007 = some suffix6008 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_4.l.r T5_8.r.l ([3555681304046403590] ++ tail) = some tail from by
      intro tail
      rfl) suffix6008
  | decide +kernel

theorem ok_root_9_4_8_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_4.l.r T5_8.r.r suffix6008 = some suffix6041 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_4.l.r T5_8.r.r ([0, 783, 783, 783, 783, 227, 227, 783, 783, 227, 227, 227, 783, 227, 227, 227, 227, 783, 783, 783, 783, 783, 783, 783, 783, 227, 783, 783, 783, 227, 227, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix6041
  | decide +kernel

theorem ok_root_9_4_8_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_4.l.l T5_8.r.l suffix6041 = some suffix6074 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_4.l.l T5_8.r.l ([0, 227, 111, 227, 227, 9, 227, 4607470760629838662, 227, 111, 111, 227, 227, 227, 227, 227, 227, 111, 111, 4572544713854443526, 4231053234403598342, 9, 9, 9, 9, 111, 111, 227, 111, 9, 111, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix6074
  | decide +kernel

theorem ok_root_9_4_8_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_4.l.l T5_8.r.r suffix6074 = some suffix6107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_4.l.l T5_8.r.r ([0, 111, 227, 227, 227, 227, 227, 227, 227, 111, 111, 227, 227, 111, 227, 227, 227, 111, 111, 227, 783, 111, 1531, 783, 783, 111, 111, 111, 111, 111, 111, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix6107
  | decide +kernel

theorem ok_root_9_4_8_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_4.l.r T5_8.r.l suffix6107 = some suffix6108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_4.l.r T5_8.r.l ([4041419093338365958] ++ tail) = some tail from by
      intro tail
      rfl) suffix6108
  | decide +kernel

theorem ok_root_9_4_8_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_4.l.r T5_8.r.r suffix6108 = some suffix6141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_4.l.r T5_8.r.r ([0, 227, 227, 783, 783, 227, 227, 783, 783, 227, 227, 227, 227, 227, 227, 227, 227, 783, 783, 783, 783, 783, 783, 783, 783, 227, 227, 227, 227, 227, 227, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix6141
  | decide +kernel

theorem ok_root_9_4_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_4.l.v).add T5_8.r.v) T1_1.l T2_0.l T3_9.l T4_4.l T5_8.r suffix5409 = some suffix6141 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_0.l T3_9.l T4_4.l T5_8.r suffix5410 = some suffix6141
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5810)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5610)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5510)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5476)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5443)
            · exact ok_root_9_4_8_b1_b0
            · exact ok_root_9_4_8_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5477)
            · exact ok_root_9_4_8_b1_b2
            · exact ok_root_9_4_8_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5576)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5543)
            · exact ok_root_9_4_8_b1_b4
            · exact ok_root_9_4_8_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5577)
            · exact ok_root_9_4_8_b1_b6
            · exact ok_root_9_4_8_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5710)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5676)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5643)
            · exact ok_root_9_4_8_b1_b8
            · exact ok_root_9_4_8_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5677)
            · exact ok_root_9_4_8_b1_b10
            · exact ok_root_9_4_8_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5743)
            · exact ok_root_9_4_8_b1_b12
            · exact ok_root_9_4_8_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5777)
            · exact ok_root_9_4_8_b1_b14
            · exact ok_root_9_4_8_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5943)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5876)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5874)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5841)
            · exact ok_root_9_4_8_b1_b16
            · exact ok_root_9_4_8_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5875)
            · exact ok_root_9_4_8_b1_b18
            · exact ok_root_9_4_8_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5910)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5877)
            · exact ok_root_9_4_8_b1_b20
            · exact ok_root_9_4_8_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5911)
            · exact ok_root_9_4_8_b1_b22
            · exact ok_root_9_4_8_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6041)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6007)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5974)
            · exact ok_root_9_4_8_b1_b24
            · exact ok_root_9_4_8_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6008)
            · exact ok_root_9_4_8_b1_b26
            · exact ok_root_9_4_8_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6107)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6074)
            · exact ok_root_9_4_8_b1_b28
            · exact ok_root_9_4_8_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6108)
            · exact ok_root_9_4_8_b1_b30
            · exact ok_root_9_4_8_b1_b31

theorem ok_root_9_4_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_4.r.v).add T5_8.l.v) T1_1.l T2_0.l T3_9.l T4_4.r T5_8.l suffix6141 = some suffix6142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_4.r.v).add T5_8.l.v) T1_1.l T2_0.l T3_9.l T4_4.r T5_8.l ([3770834246444187654] ++ tail) = some tail from by
      intro tail
      rfl) suffix6142
  | decide +kernel

theorem ok_root_9_4_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_4.r.v).add T5_8.r.v) T1_1.l T2_0.l T3_9.l T4_4.r T5_8.r suffix6142 = some suffix6186 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_4.r.v).add T5_8.r.v) T1_1.l T2_0.l T3_9.l T4_4.r T5_8.r ([0, 4014362731492548614, 3762776320383324166, 3717757993529593862, 4607918828476235862, 4575899121469948950, 4104583579142631430, 3870186382679920646, 3510566502874484742, 4427722538758316038, 0, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 227, 227, 783, 227, 227, 783, 3789393701268590598, 3290900173910405126, 3843902193139539974, 3407799958457299158, 3475336489333936134, 3101661543607431174, 3681641158723731462, 3236663575946072070, 3263615028111495174] ++ tail) = some tail from by
      intro tail
      rfl) suffix6186
  | decide +kernel

theorem ok_root_9_4_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.r.v).add T4_4.l.v).add T5_8.l.v) T1_1.l T2_0.l T3_9.r T4_4.l T5_8.l suffix6186 = some suffix6187 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.r.v).add T4_4.l.v).add T5_8.l.v) T1_1.l T2_0.l T3_9.r T4_4.l T5_8.l ([3643419489113425570] ++ tail) = some tail from by
      intro tail
      rfl) suffix6187
  | decide +kernel

theorem ok_root_9_4_8_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.r.l T4_4.l.l T5_8.r.l suffix6188 = some suffix6189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.r.l T4_4.l.l T5_8.r.l ([3877606704179476634] ++ tail) = some tail from by
      intro tail
      rfl) suffix6189
  | decide +kernel

theorem ok_root_9_4_8_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.r.l T4_4.l.l T5_8.r.r suffix6189 = some suffix6222 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.r.l T4_4.l.l T5_8.r.r ([0, 1243, 1243, 783, 783, 1243, 1243, 1243, 1243, 1243, 783, 783, 783, 1243, 1243, 1243, 1243, 1243, 1243, 783, 783, 1243, 1243, 1243, 1243, 1243, 783, 783, 783, 1243, 1243, 1243, 1243] ++ tail) = some tail from by
      intro tail
      rfl) suffix6222
  | decide +kernel

theorem ok_root_9_4_8_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.r.l T4_4.l.r T5_8.r.l suffix6222 = some suffix6223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.r.l T4_4.l.r T5_8.r.l ([4183851169620371050] ++ tail) = some tail from by
      intro tail
      rfl) suffix6223
  | decide +kernel

theorem ok_root_9_4_8_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.r.l T4_4.l.r T5_8.r.r suffix6223 = some suffix6254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.r.l T4_4.l.r T5_8.r.r ([0, 783, 375, 783, 375, 1243, 1243, 375, 783, 783, 783, 375, 1243, 783, 1243, 783, 783, 783, 783, 783, 1243, 1243, 783, 783, 783, 783, 783, 1243, 783, 783, 783] ++ tail) = some tail from by
      intro tail
      rfl) suffix6254
  | decide +kernel

theorem ok_root_9_4_8_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.r.r T4_4.l.l T5_8.r.l suffix6254 = some suffix6255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.r.r T4_4.l.l T5_8.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix6255
  | decide +kernel

theorem ok_root_9_4_8_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.r.r T4_4.l.l T5_8.r.r suffix6255 = some suffix6256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.r.r T4_4.l.l T5_8.r.r ([3526448967137106802] ++ tail) = some tail from by
      intro tail
      rfl) suffix6256
  | decide +kernel

theorem ok_root_9_4_8_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.r.r T4_4.l.r T5_8.r.l suffix6256 = some suffix6256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.r.r T4_4.l.r T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6256
  | decide +kernel

theorem ok_root_9_4_8_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.r.r T4_4.l.r T5_8.r.r suffix6256 = some suffix6257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.r.r T4_4.l.r T5_8.r.r ([3868599041386838506] ++ tail) = some tail from by
      intro tail
      rfl) suffix6257
  | decide +kernel

theorem ok_root_9_4_8_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.r.l T4_4.l.l T5_8.r.l suffix6257 = some suffix6278 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.r.l T4_4.l.l T5_8.r.l ([0, 1243, 1243, 1243, 1243, 1243, 227, 227, 1243, 1243, 1243, 1243, 1243, 1243, 1243, 227, 227, 227, 227, 1243, 1243] ++ tail) = some tail from by
      intro tail
      rfl) suffix6278
  | decide +kernel

theorem ok_root_9_4_8_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.r.l T4_4.l.l T5_8.r.r suffix6278 = some suffix6311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.r.l T4_4.l.l T5_8.r.r ([0, 1243, 783, 783, 783, 1243, 1243, 1243, 1243, 227, 227, 227, 227, 1243, 1243, 1243, 1243, 1243, 783, 227, 783, 1243, 1243, 1243, 783, 227, 227, 227, 227, 1243, 1243, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix6311
  | decide +kernel

theorem ok_root_9_4_8_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.r.l T4_4.l.r T5_8.r.l suffix6311 = some suffix6312 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.r.l T4_4.l.r T5_8.r.l ([4039736238869669330] ++ tail) = some tail from by
      intro tail
      rfl) suffix6312
  | decide +kernel

theorem ok_root_9_4_8_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.r.l T4_4.l.r T5_8.r.r suffix6312 = some suffix6345 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.r.l T4_4.l.r T5_8.r.r ([0, 783, 783, 783, 783, 1243, 783, 783, 783, 227, 227, 227, 227, 1243, 783, 1243, 783, 783, 783, 783, 783, 783, 783, 783, 783, 227, 227, 227, 227, 227, 227, 783, 783] ++ tail) = some tail from by
      intro tail
      rfl) suffix6345
  | decide +kernel

theorem ok_root_9_4_8_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.r.r T4_4.l.l T5_8.r.l suffix6345 = some suffix6346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.r.r T4_4.l.l T5_8.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix6346
  | decide +kernel

theorem ok_root_9_4_8_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.r.r T4_4.l.l T5_8.r.r suffix6346 = some suffix6347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.r.r T4_4.l.l T5_8.r.r ([1297122055155723338] ++ tail) = some tail from by
      intro tail
      rfl) suffix6347
  | decide +kernel

theorem ok_root_9_4_8_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.r.r T4_4.l.r T5_8.r.l suffix6347 = some suffix6348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.r.r T4_4.l.r T5_8.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix6348
  | decide +kernel

theorem ok_root_9_4_8_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.r.r T4_4.l.r T5_8.r.r suffix6348 = some suffix6365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.r.r T4_4.l.r T5_8.r.r ([0, 1243, 1243, 1243, 1243, 1243, 1243, 1243, 1243, 1243, 1243, 1243, 1243, 1243, 1243, 1243, 1243] ++ tail) = some tail from by
      intro tail
      rfl) suffix6365
  | decide +kernel

theorem ok_root_9_4_8_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.r.l T4_4.l.l T5_8.r.l suffix6365 = some suffix6366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.r.l T4_4.l.l T5_8.r.l ([4229335037457626866] ++ tail) = some tail from by
      intro tail
      rfl) suffix6366
  | decide +kernel

theorem ok_root_9_4_8_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_9.r.l T4_4.l.l T5_8.r.r suffix6366 = some suffix6384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_9.r.l T4_4.l.l T5_8.r.r ([0, 9, 9, 9, 783, 1243, 1243, 1243, 783, 783, 1243, 1243, 1243, 1243, 9, 9, 9, 783] ++ tail) = some tail from by
      intro tail
      rfl) suffix6384
  | decide +kernel

theorem ok_root_9_4_8_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.r.l T4_4.l.r T5_8.r.l suffix6384 = some suffix6385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.r.l T4_4.l.r T5_8.r.l ([4563066743820862214] ++ tail) = some tail from by
      intro tail
      rfl) suffix6385
  | decide +kernel

theorem ok_root_9_4_8_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_9.r.l T4_4.l.r T5_8.r.r suffix6385 = some suffix6408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_9.r.l T4_4.l.r T5_8.r.r ([0, 783, 783, 783, 783, 9, 9, 783, 783, 783, 783, 1243, 783, 1243, 783, 783, 783, 783, 783, 783, 783, 9, 783] ++ tail) = some tail from by
      intro tail
      rfl) suffix6408
  | decide +kernel

theorem ok_root_9_4_8_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.r.r T4_4.l.l T5_8.r.l suffix6408 = some suffix6408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.r.r T4_4.l.l T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6408
  | decide +kernel

theorem ok_root_9_4_8_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_9.r.r T4_4.l.l T5_8.r.r suffix6408 = some suffix6409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_9.r.r T4_4.l.l T5_8.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix6409
  | decide +kernel

theorem ok_root_9_4_8_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.r.r T4_4.l.r T5_8.r.l suffix6409 = some suffix6409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.r.r T4_4.l.r T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6409
  | decide +kernel

theorem ok_root_9_4_8_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_9.r.r T4_4.l.r T5_8.r.r suffix6409 = some suffix6410 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_9.r.r T4_4.l.r T5_8.r.r ([3626823526092945434] ++ tail) = some tail from by
      intro tail
      rfl) suffix6410
  | decide +kernel

theorem ok_root_9_4_8_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_9.r.l T4_4.l.l T5_8.r.l suffix6410 = some suffix6411 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_9.r.l T4_4.l.l T5_8.r.l ([4318958901565003234] ++ tail) = some tail from by
      intro tail
      rfl) suffix6411
  | decide +kernel

theorem ok_root_9_4_8_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_9.r.l T4_4.l.l T5_8.r.r suffix6411 = some suffix6443 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_9.r.l T4_4.l.l T5_8.r.r ([0, 1243, 1243, 783, 783, 1243, 1243, 1243, 1243, 227, 227, 227, 227, 1243, 1243, 227, 227, 1243, 1243, 1243, 783, 1243, 1243, 1243, 227, 227, 227, 227, 1243, 1243, 1243, 1243] ++ tail) = some tail from by
      intro tail
      rfl) suffix6443
  | decide +kernel

theorem ok_root_9_4_8_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_9.r.l T4_4.l.r T5_8.r.l suffix6443 = some suffix6444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_9.r.l T4_4.l.r T5_8.r.l ([4607777774002626974] ++ tail) = some tail from by
      intro tail
      rfl) suffix6444
  | decide +kernel

theorem ok_root_9_4_8_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_9.r.l T4_4.l.r T5_8.r.r suffix6444 = some suffix6477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_9.r.l T4_4.l.r T5_8.r.r ([0, 783, 783, 783, 783, 1243, 783, 783, 783, 227, 227, 227, 227, 227, 227, 783, 227, 783, 783, 783, 783, 1243, 783, 9, 783, 227, 227, 227, 227, 1243, 227, 1243, 783] ++ tail) = some tail from by
      intro tail
      rfl) suffix6477
  | decide +kernel

theorem ok_root_9_4_8_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_9.r.r T4_4.l.l T5_8.r.l suffix6477 = some suffix6478 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_9.r.r T4_4.l.l T5_8.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix6478
  | decide +kernel

theorem ok_root_9_4_8_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_9.r.r T4_4.l.l T5_8.r.r suffix6478 = some suffix6488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_9.r.r T4_4.l.l T5_8.r.r ([0, 1243, 1243, 1243, 1243, 1243, 1243, 1243, 1243, 1243] ++ tail) = some tail from by
      intro tail
      rfl) suffix6488
  | decide +kernel

theorem ok_root_9_4_8_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_9.r.r T4_4.l.r T5_8.r.l suffix6488 = some suffix6489 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_9.r.r T4_4.l.r T5_8.r.l ([4436052199718610258] ++ tail) = some tail from by
      intro tail
      rfl) suffix6489
  | decide +kernel

theorem ok_root_9_4_8_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_9.r.r T4_4.l.r T5_8.r.r suffix6489 = some suffix6505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_9.r.r T4_4.l.r T5_8.r.r ([0, 1243, 1243, 1243, 1243, 1243, 1243, 1243, 1243, 1243, 1243, 1243, 1243, 1243, 1243, 1243] ++ tail) = some tail from by
      intro tail
      rfl) suffix6505
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_00
