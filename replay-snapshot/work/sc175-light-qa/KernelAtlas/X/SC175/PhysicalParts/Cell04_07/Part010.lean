import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_07.Part009

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_7_6 : run_root_9_7 T5_6 suffix9921 = some suffix9922 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_6 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9922
  | decide +kernel

theorem ok_root_9_7_7 : run_root_9_7 T5_7 suffix9922 = some suffix9922 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9922
  | decide +kernel

theorem ok_root_9_7_8 : run_root_9_7 T5_8 suffix9922 = some suffix9922 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9922
  | decide +kernel

theorem ok_root_9_7_9 : run_root_9_7 T5_9 suffix9922 = some suffix9922 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9922
  | decide +kernel

theorem ok_root_9_7_10 : run_root_9_7 T5_10 suffix9922 = some suffix9922 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9922
  | decide +kernel

theorem ok_root_9_7_11 : run_root_9_7 T5_11 suffix9922 = some suffix9922 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9922
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix9241 = some suffix9922 := by
  have h12 : allH [] run_root_9_7 suffix9922 = some suffix9922 := rfl
  have h11 := prepend (f := run_root_9_7) ok_root_9_7_11 h12
  have h10 := prepend (f := run_root_9_7) ok_root_9_7_10 h11
  have h9 := prepend (f := run_root_9_7) ok_root_9_7_9 h10
  have h8 := prepend (f := run_root_9_7) ok_root_9_7_8 h9
  have h7 := prepend (f := run_root_9_7) ok_root_9_7_7 h8
  have h6 := prepend (f := run_root_9_7) ok_root_9_7_6 h7
  have h5 := prepend (f := run_root_9_7) ok_root_9_7_5 h6
  have h4 := prepend (f := run_root_9_7) ok_root_9_7_4 h5
  have h3 := prepend (f := run_root_9_7) ok_root_9_7_3 h4
  have h2 := prepend (f := run_root_9_7) ok_root_9_7_2 h3
  have h1 := prepend (f := run_root_9_7) ok_root_9_7_1 h2
  have h0 := prepend (f := run_root_9_7) ok_root_9_7_0 h1
  exact h0

noncomputable def run_root_9_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_7.v).add T3_9.v).add T4_8.v).add v.v) T1_4 T2_7 T3_9 T4_8 v

theorem ok_root_9_8_0 : run_root_9_8 T5_0 suffix9922 = some suffix9922 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9922
  | decide +kernel

theorem ok_root_9_8_1 : run_root_9_8 T5_1 suffix9922 = some suffix9922 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9922
  | decide +kernel

theorem ok_root_9_8_2 : run_root_9_8 T5_2 suffix9922 = some suffix9922 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9922
  | decide +kernel

theorem ok_root_9_8_3 : run_root_9_8 T5_3 suffix9922 = some suffix9923 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9923
  | decide +kernel

theorem ok_root_9_8_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_8.l.v).add T5_4.l.v) T1_4.l T2_7.l T3_9.l T4_8.l T5_4.l suffix9924 = some suffix9924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_8.l.v).add T5_4.l.v) T1_4.l T2_7.l T3_9.l T4_8.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9924
  | decide +kernel

theorem ok_root_9_8_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_8.l.v).add T5_4.r.v) T1_4.l T2_7.l T3_9.l T4_8.l T5_4.r suffix9924 = some suffix9925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_8.l.v).add T5_4.r.v) T1_4.l T2_7.l T3_9.l T4_8.l T5_4.r ([3475073052783915014] ++ tail) = some tail from by
      intro tail
      rfl) suffix9925
  | decide +kernel

theorem ok_root_9_8_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_8.r.v).add T5_4.l.v) T1_4.l T2_7.l T3_9.l T4_8.r T5_4.l suffix9925 = some suffix9925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_8.r.v).add T5_4.l.v) T1_4.l T2_7.l T3_9.l T4_8.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9925
  | decide +kernel

theorem ok_root_9_8_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_8.r.v).add T5_4.r.v) T1_4.l T2_7.l T3_9.l T4_8.r T5_4.r suffix9925 = some suffix9926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_8.r.v).add T5_4.r.v) T1_4.l T2_7.l T3_9.l T4_8.r T5_4.r ([3020096124522639366] ++ tail) = some tail from by
      intro tail
      rfl) suffix9926
  | decide +kernel

theorem ok_root_9_8_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_8.l.v).add T5_4.l.v) T1_4.l T2_7.l T3_9.r T4_8.l T5_4.l suffix9926 = some suffix9926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_8.l.v).add T5_4.l.v) T1_4.l T2_7.l T3_9.r T4_8.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9926
  | decide +kernel

theorem ok_root_9_8_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_8.l.v).add T5_4.r.v) T1_4.l T2_7.l T3_9.r T4_8.l T5_4.r suffix9926 = some suffix9926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_8.l.v).add T5_4.r.v) T1_4.l T2_7.l T3_9.r T4_8.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9926
  | decide +kernel

theorem ok_root_9_8_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_8.r.v).add T5_4.l.v) T1_4.l T2_7.l T3_9.r T4_8.r T5_4.l suffix9926 = some suffix9926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_8.r.v).add T5_4.l.v) T1_4.l T2_7.l T3_9.r T4_8.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9926
  | decide +kernel

theorem ok_root_9_8_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_8.r.v).add T5_4.r.v) T1_4.l T2_7.l T3_9.r T4_8.r T5_4.r suffix9926 = some suffix9926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_8.r.v).add T5_4.r.v) T1_4.l T2_7.l T3_9.r T4_8.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9926
  | decide +kernel

theorem ok_root_9_8_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_8.l.v).add T5_4.l.v) T1_4.l T2_7.r T3_9.l T4_8.l T5_4.l suffix9926 = some suffix9927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_8.l.v).add T5_4.l.v) T1_4.l T2_7.r T3_9.l T4_8.l T5_4.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix9927
  | decide +kernel

theorem ok_root_9_8_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_8.l.v).add T5_4.r.v) T1_4.l T2_7.r T3_9.l T4_8.l T5_4.r suffix9927 = some suffix9942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_8.l.v).add T5_4.r.v) T1_4.l T2_7.r T3_9.l T4_8.l T5_4.r ([0, 1, 1, 1, 3591920824828063750, 1, 3465767632072200198, 1, 1, 1, 3753637403029549062, 1, 3645507374819831814, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix9942
  | decide +kernel

theorem ok_root_9_8_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_8.r.v).add T5_4.l.v) T1_4.l T2_7.r T3_9.l T4_8.r T5_4.l suffix9942 = some suffix9942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_8.r.v).add T5_4.l.v) T1_4.l T2_7.r T3_9.l T4_8.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9942
  | decide +kernel

theorem ok_root_9_8_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_8.r.v).add T5_4.r.v) T1_4.l T2_7.r T3_9.l T4_8.r T5_4.r suffix9942 = some suffix9943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_8.r.v).add T5_4.r.v) T1_4.l T2_7.r T3_9.l T4_8.r T5_4.r ([3181821657705672710] ++ tail) = some tail from by
      intro tail
      rfl) suffix9943
  | decide +kernel

theorem ok_root_9_8_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_8.l.v).add T5_4.l.v) T1_4.l T2_7.r T3_9.r T4_8.l T5_4.l suffix9943 = some suffix9943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_8.l.v).add T5_4.l.v) T1_4.l T2_7.r T3_9.r T4_8.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9943
  | decide +kernel

theorem ok_root_9_8_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_8.l.v).add T5_4.r.v) T1_4.l T2_7.r T3_9.r T4_8.l T5_4.r suffix9943 = some suffix9944 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_8.l.v).add T5_4.r.v) T1_4.l T2_7.r T3_9.r T4_8.l T5_4.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix9944
  | decide +kernel

theorem ok_root_9_8_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_8.r.v).add T5_4.l.v) T1_4.l T2_7.r T3_9.r T4_8.r T5_4.l suffix9944 = some suffix9944 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_8.r.v).add T5_4.l.v) T1_4.l T2_7.r T3_9.r T4_8.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9944
  | decide +kernel

theorem ok_root_9_8_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_8.r.v).add T5_4.r.v) T1_4.l T2_7.r T3_9.r T4_8.r T5_4.r suffix9944 = some suffix9945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_8.r.v).add T5_4.r.v) T1_4.l T2_7.r T3_9.r T4_8.r T5_4.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix9945
  | decide +kernel

theorem ok_root_9_8_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_8.l.v).add T5_4.l.v) T1_4.r T2_7.l T3_9.l T4_8.l T5_4.l suffix9945 = some suffix9945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_8.l.v).add T5_4.l.v) T1_4.r T2_7.l T3_9.l T4_8.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9945
  | decide +kernel

theorem ok_root_9_8_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_8.l.v).add T5_4.r.v) T1_4.r T2_7.l T3_9.l T4_8.l T5_4.r suffix9945 = some suffix9955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_8.l.v).add T5_4.r.v) T1_4.r T2_7.l T3_9.l T4_8.l T5_4.r ([0, 2606726572110533150, 3209862068890595334, 3083958693469589510, 2786704143849254918, 3227959438182035590, 2453982699577143518, 1868690386730111750, 1391283313393529702, 2471697748277334734] ++ tail) = some tail from by
      intro tail
      rfl) suffix9955
  | decide +kernel

theorem ok_root_9_8_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_8.r.v).add T5_4.l.v) T1_4.r T2_7.l T3_9.l T4_8.r T5_4.l suffix9955 = some suffix9955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_8.r.v).add T5_4.l.v) T1_4.r T2_7.l T3_9.l T4_8.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9955
  | decide +kernel

theorem ok_root_9_8_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_8.r.v).add T5_4.r.v) T1_4.r T2_7.l T3_9.l T4_8.r T5_4.r suffix9955 = some suffix9956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_8.r.v).add T5_4.r.v) T1_4.r T2_7.l T3_9.l T4_8.r T5_4.r ([1255727639109300334] ++ tail) = some tail from by
      intro tail
      rfl) suffix9956
  | decide +kernel

theorem ok_root_9_8_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_8.l.v).add T5_4.l.v) T1_4.r T2_7.l T3_9.r T4_8.l T5_4.l suffix9956 = some suffix9956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_8.l.v).add T5_4.l.v) T1_4.r T2_7.l T3_9.r T4_8.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9956
  | decide +kernel

theorem ok_root_9_8_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_8.l.v).add T5_4.r.v) T1_4.r T2_7.l T3_9.r T4_8.l T5_4.r suffix9956 = some suffix9957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_8.l.v).add T5_4.r.v) T1_4.r T2_7.l T3_9.r T4_8.l T5_4.r ([3155871057994641510] ++ tail) = some tail from by
      intro tail
      rfl) suffix9957
  | decide +kernel

theorem ok_root_9_8_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_8.r.v).add T5_4.l.v) T1_4.r T2_7.l T3_9.r T4_8.r T5_4.l suffix9957 = some suffix9957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_8.r.v).add T5_4.l.v) T1_4.r T2_7.l T3_9.r T4_8.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9957
  | decide +kernel

theorem ok_root_9_8_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_8.r.v).add T5_4.r.v) T1_4.r T2_7.l T3_9.r T4_8.r T5_4.r suffix9957 = some suffix9957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_8.r.v).add T5_4.r.v) T1_4.r T2_7.l T3_9.r T4_8.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9957
  | decide +kernel

theorem ok_root_9_8_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_8.l.v).add T5_4.l.v) T1_4.r T2_7.r T3_9.l T4_8.l T5_4.l suffix9957 = some suffix9958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_8.l.v).add T5_4.l.v) T1_4.r T2_7.r T3_9.l T4_8.l T5_4.l ([3308616779830661126] ++ tail) = some tail from by
      intro tail
      rfl) suffix9958
  | decide +kernel

theorem ok_root_9_8_4_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_8.l.l T5_4.r.l suffix9959 = some suffix9960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_8.l.l T5_4.r.l ([3380638678672404486] ++ tail) = some tail from by
      intro tail
      rfl) suffix9960
  | decide +kernel

theorem ok_root_9_8_4_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_8.l.l T5_4.r.r suffix9960 = some suffix9993 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_8.l.l T5_4.r.r ([0, 1227, 1227, 1227, 1227, 1319, 1227, 1227, 1227, 1319, 1227, 1227, 1227, 1319, 1227, 1227, 1227, 1319, 1227, 1227, 1227, 1319, 1227, 1227, 1227, 1319, 1227, 1227, 1227, 1319, 1227, 1227, 1227] ++ tail) = some tail from by
      intro tail
      rfl) suffix9993
  | decide +kernel

theorem ok_root_9_8_4_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_8.l.r T5_4.r.l suffix9993 = some suffix9994 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_8.l.r T5_4.r.l ([3209493530128486406] ++ tail) = some tail from by
      intro tail
      rfl) suffix9994
  | decide +kernel

theorem ok_root_9_8_4_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_8.l.r T5_4.r.r suffix9994 = some suffix10019 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_8.l.r T5_4.r.r ([0, 1227, 1227, 1227, 1227, 1227, 1227, 1227, 1227, 1227, 1227, 1227, 443, 1227, 1227, 1227, 1227, 1227, 1227, 1227, 1227, 1227, 1227, 1227, 1227] ++ tail) = some tail from by
      intro tail
      rfl) suffix10019
  | decide +kernel

theorem ok_root_9_8_4_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_8.l.l T5_4.r.l suffix10019 = some suffix10020 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_8.l.l T5_4.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix10020
  | decide +kernel

theorem ok_root_9_8_4_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_8.l.l T5_4.r.r suffix10020 = some suffix10021 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_8.l.l T5_4.r.r ([3425823564886208518] ++ tail) = some tail from by
      intro tail
      rfl) suffix10021
  | decide +kernel

theorem ok_root_9_8_4_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_8.l.r T5_4.r.l suffix10021 = some suffix10022 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_8.l.r T5_4.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix10022
  | decide +kernel

theorem ok_root_9_8_4_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_8.l.r T5_4.r.r suffix10022 = some suffix10023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_8.l.r T5_4.r.r ([3236628863609335814] ++ tail) = some tail from by
      intro tail
      rfl) suffix10023
  | decide +kernel

theorem ok_root_9_8_4_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_8.l.l T5_4.r.l suffix10023 = some suffix10024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_8.l.l T5_4.r.l ([3528897234516373510] ++ tail) = some tail from by
      intro tail
      rfl) suffix10024
  | decide +kernel

theorem ok_root_9_8_4_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_8.l.l T5_4.r.r suffix10024 = some suffix10057 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_8.l.l T5_4.r.r ([0, 1319, 1319, 1227, 1227, 1319, 1319, 1227, 431, 431, 431, 431, 431, 431, 431, 431, 431, 1319, 1319, 1227, 431, 1319, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix10057
  | decide +kernel

theorem ok_root_9_8_4_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_8.l.r T5_4.r.l suffix10057 = some suffix10058 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_8.l.r T5_4.r.l ([3407282847142580230] ++ tail) = some tail from by
      intro tail
      rfl) suffix10058
  | decide +kernel

theorem ok_root_9_8_4_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_8.l.r T5_4.r.r suffix10058 = some suffix10090 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_8.l.r T5_4.r.r ([0, 1227, 1227, 1227, 1227, 1227, 1227, 1227, 1227, 431, 431, 1227, 431, 431, 1227, 431, 1227, 1227, 1227, 1227, 1227, 431, 1227, 1227, 431, 431, 1227, 431, 431, 431, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix10090
  | decide +kernel

theorem ok_root_9_8_4_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_8.l.l T5_4.r.l suffix10090 = some suffix10091 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_8.l.l T5_4.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix10091
  | decide +kernel

theorem ok_root_9_8_4_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_8.l.l T5_4.r.r suffix10091 = some suffix10092 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_8.l.l T5_4.r.r ([3565075003054624774] ++ tail) = some tail from by
      intro tail
      rfl) suffix10092
  | decide +kernel

theorem ok_root_9_8_4_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_8.l.r T5_4.r.l suffix10092 = some suffix10093 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_8.l.r T5_4.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix10093
  | decide +kernel

theorem ok_root_9_8_4_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_8.l.r T5_4.r.r suffix10093 = some suffix10094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_8.l.r T5_4.r.r ([3407379080808738822] ++ tail) = some tail from by
      intro tail
      rfl) suffix10094
  | decide +kernel

theorem ok_root_9_8_4_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_8.l.l T5_4.r.l suffix10094 = some suffix10095 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_8.l.l T5_4.r.l ([2885897779064754182] ++ tail) = some tail from by
      intro tail
      rfl) suffix10095
  | decide +kernel

theorem ok_root_9_8_4_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_8.l.l T5_4.r.r suffix10095 = some suffix10128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_8.l.l T5_4.r.r ([0, 1319, 1319, 1227, 1227, 1319, 1319, 1227, 1227, 1319, 1319, 1227, 1227, 1319, 1319, 1227, 1227, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1227, 1319, 1319, 1319, 1227, 1127, 1319, 1319, 1227] ++ tail) = some tail from by
      intro tail
      rfl) suffix10128
  | decide +kernel

theorem ok_root_9_8_4_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_8.l.r T5_4.r.l suffix10128 = some suffix10129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_8.l.r T5_4.r.l ([2462507414260281574] ++ tail) = some tail from by
      intro tail
      rfl) suffix10129
  | decide +kernel

theorem ok_root_9_8_4_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_8.l.r T5_4.r.r suffix10129 = some suffix10158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_8.l.r T5_4.r.r ([0, 1227, 1227, 1227, 1227, 1227, 1227, 1227, 1227, 1227, 1227, 1227, 1227, 1227, 1227, 1319, 1227, 1227, 1227, 1227, 1227, 1227, 1227, 1227, 1227, 1227, 1227, 1227, 1227] ++ tail) = some tail from by
      intro tail
      rfl) suffix10158
  | decide +kernel

theorem ok_root_9_8_4_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_8.l.l T5_4.r.l suffix10158 = some suffix10159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_8.l.l T5_4.r.l ([3146991830931353606] ++ tail) = some tail from by
      intro tail
      rfl) suffix10159
  | decide +kernel

theorem ok_root_9_8_4_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_8.l.l T5_4.r.r suffix10159 = some suffix10160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_8.l.l T5_4.r.r ([2849991320883613910] ++ tail) = some tail from by
      intro tail
      rfl) suffix10160
  | decide +kernel

theorem ok_root_9_8_4_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_8.l.r T5_4.r.l suffix10160 = some suffix10161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_8.l.r T5_4.r.l ([2849798776686301190] ++ tail) = some tail from by
      intro tail
      rfl) suffix10161
  | decide +kernel

theorem ok_root_9_8_4_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_8.l.r T5_4.r.r suffix10161 = some suffix10162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_8.l.r T5_4.r.r ([2453886148988997638] ++ tail) = some tail from by
      intro tail
      rfl) suffix10162
  | decide +kernel

theorem ok_root_9_8_4_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_8.l.l T5_4.r.l suffix10162 = some suffix10163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_8.l.l T5_4.r.l ([3209607784747913222] ++ tail) = some tail from by
      intro tail
      rfl) suffix10163
  | decide +kernel

theorem ok_root_9_8_4_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_8.l.l T5_4.r.r suffix10163 = some suffix10196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_8.l.l T5_4.r.r ([0, 1127, 1127, 1319, 1227, 1127, 1127, 1227, 431, 431, 367, 431, 431, 431, 431, 431, 431, 1127, 367, 1319, 1319, 1127, 1127, 1319, 1227, 1127, 367, 1127, 431, 1127, 431, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix10196
  | decide +kernel

theorem ok_root_9_8_4_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_8.l.r T5_4.r.l suffix10196 = some suffix10197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_8.l.r T5_4.r.l ([2912423629402632198] ++ tail) = some tail from by
      intro tail
      rfl) suffix10197
  | decide +kernel

theorem ok_root_9_8_4_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_8.l.r T5_4.r.r suffix10197 = some suffix10230 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_8.l.r T5_4.r.r ([0, 1227, 1227, 1227, 1227, 1227, 431, 1227, 1227, 431, 431, 1227, 431, 431, 431, 431, 431, 1319, 1227, 1227, 1227, 1227, 1227, 1227, 1227, 2524973658540077590, 431, 2371790024640295662, 1227, 431, 431, 1227, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix10230
  | decide +kernel

theorem ok_root_9_8_4_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_8.l.l T5_4.r.l suffix10230 = some suffix10231 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_8.l.l T5_4.r.l ([3299776066762420230] ++ tail) = some tail from by
      intro tail
      rfl) suffix10231
  | decide +kernel

theorem ok_root_9_8_4_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_8.l.l T5_4.r.r suffix10231 = some suffix10264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_8.l.l T5_4.r.r ([0, 1127, 1319, 1319, 431, 3408020100827320326, 1319, 1, 1227, 431, 431, 431, 431, 1127, 431, 431, 431, 1127, 1127, 1319, 1227, 1127, 1127, 3003122693025894406, 1319, 1127, 431, 431, 431, 1127, 1127, 3173943171603722246, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix10264
  | decide +kernel

theorem ok_root_9_8_4_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_8.l.r T5_4.r.l suffix10264 = some suffix10265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_8.l.r T5_4.r.l ([3065598192872083462] ++ tail) = some tail from by
      intro tail
      rfl) suffix10265
  | decide +kernel

theorem ok_root_9_8_4_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_8.l.r T5_4.r.r suffix10265 = some suffix10297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_8.l.r T5_4.r.r ([0, 1227, 431, 1227, 1227, 1227, 1227, 1227, 431, 431, 431, 431, 431, 431, 431, 431, 1227, 1227, 1227, 1227, 2841019786416869382, 1227, 1227, 1227, 431, 431, 431, 431, 431, 431, 1227, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix10297
  | decide +kernel

theorem ok_root_9_8_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_8.l.v).add T5_4.r.v) T1_4.r T2_7.r T3_9.l T4_8.l T5_4.r suffix9958 = some suffix10297 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_7.r T3_9.l T4_8.l T5_4.r suffix9959 = some suffix10297
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10094)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10023)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10019)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9993)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9960)
            · exact ok_root_9_8_4_b25_b0
            · exact ok_root_9_8_4_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9994)
            · exact ok_root_9_8_4_b25_b2
            · exact ok_root_9_8_4_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10021)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10020)
            · exact ok_root_9_8_4_b25_b4
            · exact ok_root_9_8_4_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10022)
            · exact ok_root_9_8_4_b25_b6
            · exact ok_root_9_8_4_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10090)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10057)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10024)
            · exact ok_root_9_8_4_b25_b8
            · exact ok_root_9_8_4_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10058)
            · exact ok_root_9_8_4_b25_b10
            · exact ok_root_9_8_4_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10092)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10091)
            · exact ok_root_9_8_4_b25_b12
            · exact ok_root_9_8_4_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10093)
            · exact ok_root_9_8_4_b25_b14
            · exact ok_root_9_8_4_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10162)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10158)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10128)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10095)
            · exact ok_root_9_8_4_b25_b16
            · exact ok_root_9_8_4_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10129)
            · exact ok_root_9_8_4_b25_b18
            · exact ok_root_9_8_4_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10160)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10159)
            · exact ok_root_9_8_4_b25_b20
            · exact ok_root_9_8_4_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10161)
            · exact ok_root_9_8_4_b25_b22
            · exact ok_root_9_8_4_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10230)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10196)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10163)
            · exact ok_root_9_8_4_b25_b24
            · exact ok_root_9_8_4_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10197)
            · exact ok_root_9_8_4_b25_b26
            · exact ok_root_9_8_4_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10264)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10231)
            · exact ok_root_9_8_4_b25_b28
            · exact ok_root_9_8_4_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10265)
            · exact ok_root_9_8_4_b25_b30
            · exact ok_root_9_8_4_b25_b31

theorem ok_root_9_8_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_8.r.v).add T5_4.l.v) T1_4.r T2_7.r T3_9.l T4_8.r T5_4.l suffix10297 = some suffix10297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_8.r.v).add T5_4.l.v) T1_4.r T2_7.r T3_9.l T4_8.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10297
  | decide +kernel

theorem ok_root_9_8_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_8.r.v).add T5_4.r.v) T1_4.r T2_7.r T3_9.l T4_8.r T5_4.r suffix10297 = some suffix10307 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_8.r.v).add T5_4.r.v) T1_4.r T2_7.r T3_9.l T4_8.r T5_4.r ([0, 2948258672389468166, 3056450136188612614, 3289978562596728838, 3263220324249202694, 1651868869716865814, 2030487031058002062, 2597119462507278606, 2173710891982254654, 2489305055492943878] ++ tail) = some tail from by
      intro tail
      rfl) suffix10307
  | decide +kernel

theorem ok_root_9_8_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_8.l.v).add T5_4.l.v) T1_4.r T2_7.r T3_9.r T4_8.l T5_4.l suffix10307 = some suffix10308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_8.l.v).add T5_4.l.v) T1_4.r T2_7.r T3_9.r T4_8.l T5_4.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix10308
  | decide +kernel

theorem ok_root_9_8_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_8.l.v).add T5_4.r.v) T1_4.r T2_7.r T3_9.r T4_8.l T5_4.r suffix10308 = some suffix10319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_8.l.v).add T5_4.r.v) T1_4.r T2_7.r T3_9.r T4_8.l T5_4.r ([0, 3493430129880920070, 1, 1, 1, 3074942604042989870, 2867988307604099078, 1, 3318009663885324294, 1, 3047750246583267334] ++ tail) = some tail from by
      intro tail
      rfl) suffix10319
  | decide +kernel

theorem ok_root_9_8_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_8.r.v).add T5_4.l.v) T1_4.r T2_7.r T3_9.r T4_8.r T5_4.l suffix10319 = some suffix10319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_8.r.v).add T5_4.l.v) T1_4.r T2_7.r T3_9.r T4_8.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10319
  | decide +kernel

theorem ok_root_9_8_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_8.r.v).add T5_4.r.v) T1_4.r T2_7.r T3_9.r T4_8.r T5_4.r suffix10319 = some suffix10322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_8.r.v).add T5_4.r.v) T1_4.r T2_7.r T3_9.r T4_8.r T5_4.r ([0, 1, 2759511645141512198] ++ tail) = some tail from by
      intro tail
      rfl) suffix10322
  | decide +kernel

theorem ok_root_9_8_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_7.v).add T3_9.v).add T4_8.v).add T5_4.v) T1_4 T2_7 T3_9 T4_8 T5_4 suffix9923 = some suffix10322 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_7 T3_9 T4_8 T5_4 suffix9924 = some suffix10322
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9945)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9926)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9926)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9925)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9924)
            · exact ok_root_9_8_4_b0
            · exact ok_root_9_8_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9925)
            · exact ok_root_9_8_4_b2
            · exact ok_root_9_8_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9926)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9926)
            · exact ok_root_9_8_4_b4
            · exact ok_root_9_8_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9926)
            · exact ok_root_9_8_4_b6
            · exact ok_root_9_8_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9943)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9942)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9927)
            · exact ok_root_9_8_4_b8
            · exact ok_root_9_8_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9942)
            · exact ok_root_9_8_4_b10
            · exact ok_root_9_8_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9944)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9943)
            · exact ok_root_9_8_4_b12
            · exact ok_root_9_8_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9944)
            · exact ok_root_9_8_4_b14
            · exact ok_root_9_8_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9957)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9956)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9955)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9945)
            · exact ok_root_9_8_4_b16
            · exact ok_root_9_8_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9955)
            · exact ok_root_9_8_4_b18
            · exact ok_root_9_8_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9957)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9956)
            · exact ok_root_9_8_4_b20
            · exact ok_root_9_8_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9957)
            · exact ok_root_9_8_4_b22
            · exact ok_root_9_8_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10307)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10297)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9958)
            · exact ok_root_9_8_4_b24
            · exact ok_root_9_8_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10297)
            · exact ok_root_9_8_4_b26
            · exact ok_root_9_8_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10319)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10308)
            · exact ok_root_9_8_4_b28
            · exact ok_root_9_8_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10319)
            · exact ok_root_9_8_4_b30
            · exact ok_root_9_8_4_b31

theorem ok_root_9_8_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_8.l.v).add T5_5.l.v) T1_4.l T2_7.l T3_9.l T4_8.l T5_5.l suffix10323 = some suffix10334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_8.l.v).add T5_5.l.v) T1_4.l T2_7.l T3_9.l T4_8.l T5_5.l ([0, 3636938859808649222, 3510759291717300230, 3020648719779762598, 3493210201735507974, 3353475287927083454, 3281471191293431814, 3308457089776062470, 3502349162198085694, 3353669205352599558, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix10334
  | decide +kernel

theorem ok_root_9_8_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_8.l.v).add T5_5.r.v) T1_4.l T2_7.l T3_9.l T4_8.l T5_5.r suffix10334 = some suffix10336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_8.l.v).add T5_5.r.v) T1_4.l T2_7.l T3_9.l T4_8.l T5_5.r ([0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix10336
  | decide +kernel

theorem ok_root_9_8_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_8.r.v).add T5_5.l.v) T1_4.l T2_7.l T3_9.l T4_8.r T5_5.l suffix10336 = some suffix10339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_8.r.v).add T5_5.l.v) T1_4.l T2_7.l T3_9.l T4_8.r T5_5.l ([0, 3101274888858144774, 3047160985652293638] ++ tail) = some tail from by
      intro tail
      rfl) suffix10339
  | decide +kernel

theorem ok_root_9_8_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_8.r.v).add T5_5.r.v) T1_4.l T2_7.l T3_9.l T4_8.r T5_5.r suffix10339 = some suffix10340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_8.r.v).add T5_5.r.v) T1_4.l T2_7.l T3_9.l T4_8.r T5_5.r ([2082686463962509694] ++ tail) = some tail from by
      intro tail
      rfl) suffix10340
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_07
