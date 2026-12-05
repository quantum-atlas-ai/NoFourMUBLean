import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell09_10.Part009

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_1_10 : run_root_3_1 T5_10 suffix11781 = some suffix11782 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_10 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix11782
  | decide +kernel

theorem ok_root_3_1_11 : run_root_3_1 T5_11 suffix11782 = some suffix11782 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11782
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix5423 = some suffix11782 := by
  have h12 : allH [] run_root_3_1 suffix11782 = some suffix11782 := rfl
  have h11 := prepend (f := run_root_3_1) ok_root_3_1_11 h12
  have h10 := prepend (f := run_root_3_1) ok_root_3_1_10 h11
  have h9 := prepend (f := run_root_3_1) ok_root_3_1_9 h10
  have h8 := prepend (f := run_root_3_1) ok_root_3_1_8 h9
  have h7 := prepend (f := run_root_3_1) ok_root_3_1_7 h8
  have h6 := prepend (f := run_root_3_1) ok_root_3_1_6 h7
  have h5 := prepend (f := run_root_3_1) ok_root_3_1_5 h6
  have h4 := prepend (f := run_root_3_1) ok_root_3_1_4 h5
  have h3 := prepend (f := run_root_3_1) ok_root_3_1_3 h4
  have h2 := prepend (f := run_root_3_1) ok_root_3_1_2 h3
  have h1 := prepend (f := run_root_3_1) ok_root_3_1_1 h2
  have h0 := prepend (f := run_root_3_1) ok_root_3_1_0 h1
  exact h0

noncomputable def run_root_3_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_10.v).add T3_3.v).add T4_2.v).add v.v) T1_9 T2_10 T3_3 T4_2 v

theorem ok_root_3_2_0 : run_root_3_2 T5_0 suffix11782 = some suffix11782 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_2 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11782
  | decide +kernel

theorem ok_root_3_2_1 : run_root_3_2 T5_1 suffix11782 = some suffix11782 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_2 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11782
  | decide +kernel

theorem ok_root_3_2_2 : run_root_3_2 T5_2 suffix11782 = some suffix11782 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_2 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11782
  | decide +kernel

theorem ok_root_3_2_3 : run_root_3_2 T5_3 suffix11782 = some suffix11782 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_2 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11782
  | decide +kernel

theorem ok_root_3_2_4 : run_root_3_2 T5_4 suffix11782 = some suffix11782 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_2 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11782
  | decide +kernel

theorem ok_root_3_2_5 : run_root_3_2 T5_5 suffix11782 = some suffix11782 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_2 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11782
  | decide +kernel

theorem ok_root_3_2_6 : run_root_3_2 T5_6 suffix11782 = some suffix11782 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_2 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11782
  | decide +kernel

theorem ok_root_3_2_7 : run_root_3_2 T5_7 suffix11782 = some suffix11784 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_2 T5_7 ([0, 1669900999029428230] ++ tail) = some tail from by
      intro tail
      rfl) suffix11784
  | decide +kernel

theorem ok_root_3_2_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.l.v).add T5_8.l.v) T1_9.l T2_10.l T3_3.l T4_2.l T5_8.l suffix11785 = some suffix11797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.l.v).add T5_8.l.v) T1_9.l T2_10.l T3_3.l T4_2.l T5_8.l ([0, 2649834339196264454, 1901753660182155270, 1, 1, 2560443489036271622, 1, 2758571477386952710, 907241097283964934, 1307744607454171142, 2028082675737579526, 1929566768195792902] ++ tail) = some tail from by
      intro tail
      rfl) suffix11797
  | decide +kernel

theorem ok_root_3_2_8_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_2.l.l T5_8.r.l suffix11798 = some suffix11799 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_2.l.l T5_8.r.l ([3298009286158278662] ++ tail) = some tail from by
      intro tail
      rfl) suffix11799
  | decide +kernel

theorem ok_root_3_2_8_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_2.l.l T5_8.r.r suffix11799 = some suffix11800 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_2.l.l T5_8.r.r ([4220837573513011454] ++ tail) = some tail from by
      intro tail
      rfl) suffix11800
  | decide +kernel

theorem ok_root_3_2_8_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_2.l.r T5_8.r.l suffix11800 = some suffix11800 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_2.l.r T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11800
  | decide +kernel

theorem ok_root_3_2_8_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_2.l.r T5_8.r.r suffix11800 = some suffix11800 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_2.l.r T5_8.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11800
  | decide +kernel

theorem ok_root_3_2_8_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_2.l.l T5_8.r.l suffix11800 = some suffix11801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_2.l.l T5_8.r.l ([3325338970147315718] ++ tail) = some tail from by
      intro tail
      rfl) suffix11801
  | decide +kernel

theorem ok_root_3_2_8_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_2.l.l T5_8.r.r suffix11801 = some suffix11802 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_2.l.l T5_8.r.r ([4194137470861582342] ++ tail) = some tail from by
      intro tail
      rfl) suffix11802
  | decide +kernel

theorem ok_root_3_2_8_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_2.l.r T5_8.r.l suffix11802 = some suffix11802 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_2.l.r T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11802
  | decide +kernel

theorem ok_root_3_2_8_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_2.l.r T5_8.r.r suffix11802 = some suffix11802 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_2.l.r T5_8.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11802
  | decide +kernel

theorem ok_root_3_2_8_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_2.l.l T5_8.r.l suffix11802 = some suffix11803 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_2.l.l T5_8.r.l ([2549695648151633926] ++ tail) = some tail from by
      intro tail
      rfl) suffix11803
  | decide +kernel

theorem ok_root_3_2_8_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_2.l.l T5_8.r.r suffix11803 = some suffix11804 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_2.l.l T5_8.r.r ([3481359731172696398] ++ tail) = some tail from by
      intro tail
      rfl) suffix11804
  | decide +kernel

theorem ok_root_3_2_8_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_2.l.r T5_8.r.l suffix11804 = some suffix11804 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_2.l.r T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11804
  | decide +kernel

theorem ok_root_3_2_8_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_2.l.r T5_8.r.r suffix11804 = some suffix11805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_2.l.r T5_8.r.r ([3422874414179065966] ++ tail) = some tail from by
      intro tail
      rfl) suffix11805
  | decide +kernel

theorem ok_root_3_2_8_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_2.l.l T5_8.r.l suffix11805 = some suffix11806 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_2.l.l T5_8.r.l ([2775390209140563974] ++ tail) = some tail from by
      intro tail
      rfl) suffix11806
  | decide +kernel

theorem ok_root_3_2_8_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_2.l.l T5_8.r.r suffix11806 = some suffix11807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_2.l.l T5_8.r.r ([3643920583686864902] ++ tail) = some tail from by
      intro tail
      rfl) suffix11807
  | decide +kernel

theorem ok_root_3_2_8_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_2.l.r T5_8.r.l suffix11807 = some suffix11807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_2.l.r T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11807
  | decide +kernel

theorem ok_root_3_2_8_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_2.l.r T5_8.r.r suffix11807 = some suffix11808 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_2.l.r T5_8.r.r ([3423411155839229958] ++ tail) = some tail from by
      intro tail
      rfl) suffix11808
  | decide +kernel

theorem ok_root_3_2_8_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_2.l.l T5_8.r.l suffix11808 = some suffix11841 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_2.l.l T5_8.r.l ([0, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 699, 347, 1247, 1247, 1247, 483, 1247, 1247, 699, 699, 1247, 1247, 1247, 1247, 1247, 1247, 699, 347, 699, 699, 699, 483, 1247, 1247] ++ tail) = some tail from by
      intro tail
      rfl) suffix11841
  | decide +kernel

theorem ok_root_3_2_8_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_2.l.l T5_8.r.r suffix11841 = some suffix11874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_2.l.l T5_8.r.r ([0, 347, 347, 1247, 1247, 483, 483, 1247, 1247, 347, 347, 347, 347, 347, 347, 483, 483, 483, 483, 1247, 1247, 483, 483, 1247, 1247, 347, 347, 483, 347, 483, 347, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix11874
  | decide +kernel

theorem ok_root_3_2_8_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_2.l.r T5_8.r.l suffix11874 = some suffix11875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_2.l.r T5_8.r.l ([3289274207408234502] ++ tail) = some tail from by
      intro tail
      rfl) suffix11875
  | decide +kernel

theorem ok_root_3_2_8_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_2.l.r T5_8.r.r suffix11875 = some suffix11876 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_2.l.r T5_8.r.r ([4167167434549502070] ++ tail) = some tail from by
      intro tail
      rfl) suffix11876
  | decide +kernel

theorem ok_root_3_2_8_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_2.l.l T5_8.r.l suffix11876 = some suffix11901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_2.l.l T5_8.r.l ([0, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247] ++ tail) = some tail from by
      intro tail
      rfl) suffix11901
  | decide +kernel

theorem ok_root_3_2_8_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_2.l.l T5_8.r.r suffix11901 = some suffix11932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_2.l.l T5_8.r.r ([0, 1247, 483, 1247, 1247, 1247, 1247, 483, 483, 1247, 483, 1247, 483, 1247, 1247, 1247, 483, 1247, 1247, 1247, 1247, 1247, 1247, 483, 95, 483, 483, 483, 483, 1247, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix11932
  | decide +kernel

theorem ok_root_3_2_8_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_2.l.r T5_8.r.l suffix11932 = some suffix11933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_2.l.r T5_8.r.l ([3289538450598453254] ++ tail) = some tail from by
      intro tail
      rfl) suffix11933
  | decide +kernel

theorem ok_root_3_2_8_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_2.l.r T5_8.r.r suffix11933 = some suffix11934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_2.l.r T5_8.r.r ([3996356743597907974] ++ tail) = some tail from by
      intro tail
      rfl) suffix11934
  | decide +kernel

theorem ok_root_3_2_8_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_2.l.l T5_8.r.l suffix11934 = some suffix11967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_2.l.l T5_8.r.l ([0, 347, 347, 1247, 347, 1247, 347, 1247, 1247, 347, 347, 1247, 347, 1247, 347, 1247, 1247, 699, 347, 699, 699, 699, 483, 699, 699, 699, 347, 699, 347, 699, 347, 699, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix11967
  | decide +kernel

theorem ok_root_3_2_8_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_2.l.l T5_8.r.r suffix11967 = some suffix12000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_2.l.l T5_8.r.r ([0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 95, 483, 347, 347, 347, 347, 347, 347, 347, 347, 347] ++ tail) = some tail from by
      intro tail
      rfl) suffix12000
  | decide +kernel

theorem ok_root_3_2_8_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_2.l.r T5_8.r.l suffix12000 = some suffix12001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_2.l.r T5_8.r.l ([2586110854729814022] ++ tail) = some tail from by
      intro tail
      rfl) suffix12001
  | decide +kernel

theorem ok_root_3_2_8_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_2.l.r T5_8.r.r suffix12001 = some suffix12002 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.r T3_3.l.l T4_2.l.r T5_8.r.r ([3459280756003438750] ++ tail) = some tail from by
      intro tail
      rfl) suffix12002
  | decide +kernel

theorem ok_root_3_2_8_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_2.l.l T5_8.r.l suffix12002 = some suffix12033 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_2.l.l T5_8.r.l ([0, 1247, 483, 1247, 1247, 1247, 1247, 1247, 1247, 483, 1247, 1247, 1247, 1247, 1247, 1247, 483, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 483, 1247, 1247, 1247, 1247, 1247, 1247] ++ tail) = some tail from by
      intro tail
      rfl) suffix12033
  | decide +kernel

theorem ok_root_3_2_8_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_2.l.l T5_8.r.r suffix12033 = some suffix12066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_2.l.l T5_8.r.r ([0, 483, 95, 483, 483, 483, 483, 1247, 483, 483, 347, 483, 483, 483, 483, 483, 483, 95, 95, 483, 483, 483, 95, 483, 483, 483, 95, 483, 483, 483, 95, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix12066
  | decide +kernel

theorem ok_root_3_2_8_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_2.l.r T5_8.r.l suffix12066 = some suffix12067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_2.l.r T5_8.r.l ([2775697608481366022] ++ tail) = some tail from by
      intro tail
      rfl) suffix12067
  | decide +kernel

theorem ok_root_3_2_8_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_2.l.r T5_8.r.r suffix12067 = some suffix12068 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.r T3_3.l.r T4_2.l.r T5_8.r.r ([3473310927597240326] ++ tail) = some tail from by
      intro tail
      rfl) suffix12068
  | decide +kernel

theorem ok_root_3_2_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.l.v).add T5_8.r.v) T1_9.l T2_10.l T3_3.l T4_2.l T5_8.r suffix11797 = some suffix12068 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_10.l T3_3.l T4_2.l T5_8.r suffix11798 = some suffix12068
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11808)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11802)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11800)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11800)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11799)
            · exact ok_root_3_2_8_b1_b0
            · exact ok_root_3_2_8_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11800)
            · exact ok_root_3_2_8_b1_b2
            · exact ok_root_3_2_8_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11802)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11801)
            · exact ok_root_3_2_8_b1_b4
            · exact ok_root_3_2_8_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11802)
            · exact ok_root_3_2_8_b1_b6
            · exact ok_root_3_2_8_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11805)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11804)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11803)
            · exact ok_root_3_2_8_b1_b8
            · exact ok_root_3_2_8_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11804)
            · exact ok_root_3_2_8_b1_b10
            · exact ok_root_3_2_8_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11807)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11806)
            · exact ok_root_3_2_8_b1_b12
            · exact ok_root_3_2_8_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11807)
            · exact ok_root_3_2_8_b1_b14
            · exact ok_root_3_2_8_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11934)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11876)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11874)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11841)
            · exact ok_root_3_2_8_b1_b16
            · exact ok_root_3_2_8_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11875)
            · exact ok_root_3_2_8_b1_b18
            · exact ok_root_3_2_8_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11932)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11901)
            · exact ok_root_3_2_8_b1_b20
            · exact ok_root_3_2_8_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11933)
            · exact ok_root_3_2_8_b1_b22
            · exact ok_root_3_2_8_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12002)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12000)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11967)
            · exact ok_root_3_2_8_b1_b24
            · exact ok_root_3_2_8_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12001)
            · exact ok_root_3_2_8_b1_b26
            · exact ok_root_3_2_8_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12066)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12033)
            · exact ok_root_3_2_8_b1_b28
            · exact ok_root_3_2_8_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12067)
            · exact ok_root_3_2_8_b1_b30
            · exact ok_root_3_2_8_b1_b31

theorem ok_root_3_2_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.r.v).add T5_8.l.v) T1_9.l T2_10.l T3_3.l T4_2.r T5_8.l suffix12068 = some suffix12068 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.r.v).add T5_8.l.v) T1_9.l T2_10.l T3_3.l T4_2.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12068
  | decide +kernel

theorem ok_root_3_2_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.r.v).add T5_8.r.v) T1_9.l T2_10.l T3_3.l T4_2.r T5_8.r suffix12068 = some suffix12069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.r.v).add T5_8.r.v) T1_9.l T2_10.l T3_3.l T4_2.r T5_8.r ([3334328061631881222] ++ tail) = some tail from by
      intro tail
      rfl) suffix12069
  | decide +kernel

theorem ok_root_3_2_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.l.v).add T5_8.l.v) T1_9.l T2_10.l T3_3.r T4_2.l T5_8.l suffix12069 = some suffix12071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.l.v).add T5_8.l.v) T1_9.l T2_10.l T3_3.r T4_2.l T5_8.l ([0, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix12071
  | decide +kernel

theorem ok_root_3_2_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.l.v).add T5_8.r.v) T1_9.l T2_10.l T3_3.r T4_2.l T5_8.r suffix12071 = some suffix12142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.l.v).add T5_8.r.v) T1_9.l T2_10.l T3_3.r T4_2.l T5_8.r ([0, 1, 4041332051714719750, 1, 3635423677641752582, 3483668472148525062, 0, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 3834473885309476870, 4357393067927969798, 0, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 0, 1247, 483, 1247, 1247, 1247, 4572074784889167878, 21, 1247, 483, 1247, 483, 3027226742191816710, 3806155586100240390, 3562961171896279046, 1247, 483, 1247, 483, 1247, 1247, 1247, 1247, 483, 483, 1247, 483, 1247, 1247, 1247, 1247, 1, 3451211001157345286, 1, 3879537119514861574, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix12142
  | decide +kernel

theorem ok_root_3_2_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.r.v).add T5_8.l.v) T1_9.l T2_10.l T3_3.r T4_2.r T5_8.l suffix12142 = some suffix12142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.r.v).add T5_8.l.v) T1_9.l T2_10.l T3_3.r T4_2.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12142
  | decide +kernel

theorem ok_root_3_2_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.r.v).add T5_8.r.v) T1_9.l T2_10.l T3_3.r T4_2.r T5_8.r suffix12142 = some suffix12143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.r.v).add T5_8.r.v) T1_9.l T2_10.l T3_3.r T4_2.r T5_8.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix12143
  | decide +kernel

theorem ok_root_3_2_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.l.v).add T5_8.l.v) T1_9.l T2_10.r T3_3.l T4_2.l T5_8.l suffix12143 = some suffix12144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.l.v).add T5_8.l.v) T1_9.l T2_10.r T3_3.l T4_2.l T5_8.l ([1172619442723360774] ++ tail) = some tail from by
      intro tail
      rfl) suffix12144
  | decide +kernel

theorem ok_root_3_2_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.l.v).add T5_8.r.v) T1_9.l T2_10.r T3_3.l T4_2.l T5_8.r suffix12144 = some suffix12298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.l.v).add T5_8.r.v) T1_9.l T2_10.r T3_3.l T4_2.l T5_8.r ([0, 1585275254412407062, 2485994496985850822, 1991074149509148678, 2774225135164129694, 17, 2053649477833466854, 0, 699, 347, 347, 509372777984160030, 347, 1567287167157866502, 347, 455101055852589454, 699, 347, 699, 699, 699, 483, 699, 699, 699, 699, 699, 699, 699, 699, 0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 483, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 483, 347, 1576452292209455110, 2476986851306713694, 0, 1247, 483, 1247, 743647919554400262, 1247, 1247, 536245013948895526, 1139, 1247, 483, 1247, 1247, 1247, 1247, 1247, 5739259742827526, 104515115402916654, 554329626600534326, 1139, 635456001117515958, 0, 483, 347, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 1720400852800688134, 483, 483, 347, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 483, 2036523033790189574, 2765393415539740678, 40980866951804090, 0, 17, 347, 617028332356956710, 483, 699, 347, 483, 483, 483, 472886756052537838, 483, 17, 374528808591553334, 0, 1139, 483, 483, 1139, 483, 483, 483, 483, 527053096799400342, 483, 1139, 483, 590209044640133438, 483, 483, 1139, 1918541325929902750] ++ tail) = some tail from by
      intro tail
      rfl) suffix12298
  | decide +kernel

theorem ok_root_3_2_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.r.v).add T5_8.l.v) T1_9.l T2_10.r T3_3.l T4_2.r T5_8.l suffix12298 = some suffix12298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.r.v).add T5_8.l.v) T1_9.l T2_10.r T3_3.l T4_2.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12298
  | decide +kernel

theorem ok_root_3_2_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.r.v).add T5_8.r.v) T1_9.l T2_10.r T3_3.l T4_2.r T5_8.r suffix12298 = some suffix12298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.r.v).add T5_8.r.v) T1_9.l T2_10.r T3_3.l T4_2.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12298
  | decide +kernel

theorem ok_root_3_2_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.r.v).add T4_2.l.v).add T5_8.l.v) T1_9.l T2_10.r T3_3.r T4_2.l T5_8.l suffix12298 = some suffix12298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.r.v).add T4_2.l.v).add T5_8.l.v) T1_9.l T2_10.r T3_3.r T4_2.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12298
  | decide +kernel

theorem ok_root_3_2_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.r.v).add T4_2.l.v).add T5_8.r.v) T1_9.l T2_10.r T3_3.r T4_2.l T5_8.r suffix12298 = some suffix12332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.r.v).add T4_2.l.v).add T5_8.r.v) T1_9.l T2_10.r T3_3.r T4_2.l T5_8.r ([0, 3062710752489603078, 1902000469592952838, 0, 1139, 483, 2423348877310525446, 483, 2270376276670812166, 1139, 3017788569049178118, 1139, 483, 483, 1139, 483, 483, 1247, 483, 1139, 483, 1247, 1247, 1139, 483, 1315358567103664134, 483, 1139, 1139, 1139, 2919184331231354886, 3802326709775544606, 3054727734932201478, 1603474979632493102] ++ tail) = some tail from by
      intro tail
      rfl) suffix12332
  | decide +kernel

theorem ok_root_3_2_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.r.v).add T4_2.r.v).add T5_8.l.v) T1_9.l T2_10.r T3_3.r T4_2.r T5_8.l suffix12332 = some suffix12332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.r.v).add T4_2.r.v).add T5_8.l.v) T1_9.l T2_10.r T3_3.r T4_2.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12332
  | decide +kernel

theorem ok_root_3_2_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.r.v).add T4_2.r.v).add T5_8.r.v) T1_9.l T2_10.r T3_3.r T4_2.r T5_8.r suffix12332 = some suffix12332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_3.r.v).add T4_2.r.v).add T5_8.r.v) T1_9.l T2_10.r T3_3.r T4_2.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12332
  | decide +kernel

theorem ok_root_3_2_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.l.v).add T4_2.l.v).add T5_8.l.v) T1_9.r T2_10.l T3_3.l T4_2.l T5_8.l suffix12332 = some suffix12370 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.l.v).add T4_2.l.v).add T5_8.l.v) T1_9.r T2_10.l T3_3.l T4_2.l T5_8.l ([0, 1642364675615879174, 2236918269921062918, 2650457908205293574, 1, 2705328304771149830, 1, 565618117955285622, 0, 699, 699, 699, 1247, 699, 699, 699, 699, 699, 699, 699, 699, 1247, 699, 699, 699, 699, 1614217367695257606, 1363027887606722574, 2127918133354573830, 1336950632690479630, 1949922820356043382, 2579199817733074950, 2625595405344755998, 2894487684203638790, 629437354028823906, 5, 1143331787997442982, 1822473407350894598] ++ tail) = some tail from by
      intro tail
      rfl) suffix12370
  | decide +kernel

theorem ok_root_3_2_8_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.l T3_3.l.l T4_2.l.l T5_8.r.l suffix12371 = some suffix12404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.l T3_3.l.l T4_2.l.l T5_8.r.l ([0, 699, 699, 1247, 1247, 1247, 1247, 1247, 1247, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 1247, 699, 1247, 699, 1247, 1247, 699, 699, 699, 699, 699, 699, 699, 699] ++ tail) = some tail from by
      intro tail
      rfl) suffix12404
  | decide +kernel

theorem ok_root_3_2_8_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.l T3_3.l.l T4_2.l.l T5_8.r.r suffix12404 = some suffix12435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.l T3_3.l.l T4_2.l.l T5_8.r.r ([0, 699, 483, 1247, 1247, 1247, 483, 1247, 1247, 483, 347, 699, 483, 483, 483, 483, 483, 699, 1247, 1247, 1247, 1247, 1247, 699, 483, 699, 699, 483, 483, 699, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix12435
  | decide +kernel

theorem ok_root_3_2_8_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.l T3_3.l.l T4_2.l.r T5_8.r.l suffix12435 = some suffix12436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.l T3_3.l.l T4_2.l.r T5_8.r.l ([3424979372710342662] ++ tail) = some tail from by
      intro tail
      rfl) suffix12436
  | decide +kernel

theorem ok_root_3_2_8_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.l T3_3.l.l T4_2.l.r T5_8.r.r suffix12436 = some suffix12437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.l T3_3.l.l T4_2.l.r T5_8.r.r ([3987849517107438326] ++ tail) = some tail from by
      intro tail
      rfl) suffix12437
  | decide +kernel

theorem ok_root_3_2_8_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.l T3_3.l.r T4_2.l.l T5_8.r.l suffix12437 = some suffix12470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.l T3_3.l.r T4_2.l.l T5_8.r.l ([0, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 699, 1247, 1247, 1247, 1247, 1247, 1247] ++ tail) = some tail from by
      intro tail
      rfl) suffix12470
  | decide +kernel

theorem ok_root_3_2_8_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.l T3_3.l.r T4_2.l.l T5_8.r.r suffix12470 = some suffix12503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.l T3_3.l.r T4_2.l.l T5_8.r.r ([0, 1247, 483, 1247, 1247, 1247, 1247, 1247, 1247, 483, 483, 1247, 483, 1247, 483, 1247, 483, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 699, 483, 1247, 483, 1247, 483, 1247, 1247] ++ tail) = some tail from by
      intro tail
      rfl) suffix12503
  | decide +kernel

theorem ok_root_3_2_8_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.l T3_3.l.r T4_2.l.r T5_8.r.l suffix12503 = some suffix12504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.l T3_3.l.r T4_2.l.r T5_8.r.l ([3416157599570829318] ++ tail) = some tail from by
      intro tail
      rfl) suffix12504
  | decide +kernel

theorem ok_root_3_2_8_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.l T3_3.l.r T4_2.l.r T5_8.r.r suffix12504 = some suffix12505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.l T3_3.l.r T4_2.l.r T5_8.r.r ([4447410467990003718] ++ tail) = some tail from by
      intro tail
      rfl) suffix12505
  | decide +kernel

theorem ok_root_3_2_8_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.r T3_3.l.l T4_2.l.l T5_8.r.l suffix12505 = some suffix12538 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.r T3_3.l.l T4_2.l.l T5_8.r.l ([0, 699, 483, 699, 699, 699, 483, 699, 699, 699, 347, 699, 699, 699, 483, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699] ++ tail) = some tail from by
      intro tail
      rfl) suffix12538
  | decide +kernel

theorem ok_root_3_2_8_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.r T3_3.l.l T4_2.l.l T5_8.r.r suffix12538 = some suffix12571 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.r T3_3.l.l T4_2.l.l T5_8.r.r ([0, 347, 347, 483, 347, 483, 347, 483, 483, 347, 347, 347, 347, 347, 347, 483, 347, 483, 483, 699, 483, 483, 483, 483, 483, 483, 347, 483, 483, 483, 483, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix12571
  | decide +kernel

theorem ok_root_3_2_8_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.r T3_3.l.l T4_2.l.r T5_8.r.l suffix12571 = some suffix12572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.r T3_3.l.l T4_2.l.r T5_8.r.l ([2343491922967662598] ++ tail) = some tail from by
      intro tail
      rfl) suffix12572
  | decide +kernel

theorem ok_root_3_2_8_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.r T3_3.l.l T4_2.l.r T5_8.r.r suffix12572 = some suffix12573 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.r T3_3.l.l T4_2.l.r T5_8.r.r ([3635583850630213814] ++ tail) = some tail from by
      intro tail
      rfl) suffix12573
  | decide +kernel

theorem ok_root_3_2_8_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.r T3_3.l.r T4_2.l.l T5_8.r.l suffix12573 = some suffix12606 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.r T3_3.l.r T4_2.l.l T5_8.r.l ([0, 699, 483, 1247, 699, 1247, 1247, 1247, 1247, 699, 483, 699, 699, 1247, 1247, 1247, 1247, 699, 699, 699, 699, 1247, 1247, 1247, 1247, 699, 699, 699, 699, 1247, 699, 1247, 699] ++ tail) = some tail from by
      intro tail
      rfl) suffix12606
  | decide +kernel

theorem ok_root_3_2_8_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.r T3_3.l.r T4_2.l.l T5_8.r.r suffix12606 = some suffix12639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.r T3_3.l.r T4_2.l.l T5_8.r.r ([0, 483, 95, 483, 483, 483, 95, 483, 483, 483, 95, 483, 483, 483, 95, 483, 483, 483, 483, 483, 483, 483, 483, 1247, 483, 483, 483, 483, 483, 483, 483, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix12639
  | decide +kernel

theorem ok_root_3_2_8_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.r T3_3.l.r T4_2.l.r T5_8.r.l suffix12639 = some suffix12640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.r T3_3.l.r T4_2.l.r T5_8.r.l ([2659140150024736774] ++ tail) = some tail from by
      intro tail
      rfl) suffix12640
  | decide +kernel

theorem ok_root_3_2_8_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.r T3_3.l.r T4_2.l.r T5_8.r.r suffix12640 = some suffix12671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.r T3_3.l.r T4_2.l.r T5_8.r.r ([0, 1247, 483, 1247, 1247, 483, 1247, 483, 483, 1247, 483, 1247, 483, 1247, 1247, 699, 483, 1247, 1247, 1247, 483, 1247, 1247, 699, 483, 1247, 1247, 1247, 483, 1247, 1247] ++ tail) = some tail from by
      intro tail
      rfl) suffix12671
  | decide +kernel

theorem ok_root_3_2_8_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.l T3_3.l.l T4_2.l.l T5_8.r.l suffix12671 = some suffix12672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.l T3_3.l.l T4_2.l.l T5_8.r.l ([2940160069522556370] ++ tail) = some tail from by
      intro tail
      rfl) suffix12672
  | decide +kernel

theorem ok_root_3_2_8_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.l T3_3.l.l T4_2.l.l T5_8.r.r suffix12672 = some suffix12673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.l T3_3.l.l T4_2.l.l T5_8.r.r ([3362983863363176458] ++ tail) = some tail from by
      intro tail
      rfl) suffix12673
  | decide +kernel

theorem ok_root_3_2_8_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.l T3_3.l.l T4_2.l.r T5_8.r.l suffix12673 = some suffix12674 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.l T3_3.l.l T4_2.l.r T5_8.r.l ([3236575211355689702] ++ tail) = some tail from by
      intro tail
      rfl) suffix12674
  | decide +kernel

theorem ok_root_3_2_8_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.l T3_3.l.l T4_2.l.r T5_8.r.r suffix12674 = some suffix12675 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.l T3_3.l.l T4_2.l.r T5_8.r.r ([3475037293094774242] ++ tail) = some tail from by
      intro tail
      rfl) suffix12675
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_10
