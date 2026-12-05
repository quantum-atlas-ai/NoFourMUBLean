import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_07.Part009

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_7 : run_root_3 T4_7 suffix9145 = some suffix9826 := by
  have h12 : allH [] run_root_3_7 suffix9826 = some suffix9826 := rfl
  have h11 := prepend (f := run_root_3_7) ok_root_3_7_11 h12
  have h10 := prepend (f := run_root_3_7) ok_root_3_7_10 h11
  have h9 := prepend (f := run_root_3_7) ok_root_3_7_9 h10
  have h8 := prepend (f := run_root_3_7) ok_root_3_7_8 h9
  have h7 := prepend (f := run_root_3_7) ok_root_3_7_7 h8
  have h6 := prepend (f := run_root_3_7) ok_root_3_7_6 h7
  have h5 := prepend (f := run_root_3_7) ok_root_3_7_5 h6
  have h4 := prepend (f := run_root_3_7) ok_root_3_7_4 h5
  have h3 := prepend (f := run_root_3_7) ok_root_3_7_3 h4
  have h2 := prepend (f := run_root_3_7) ok_root_3_7_2 h3
  have h1 := prepend (f := run_root_3_7) ok_root_3_7_1 h2
  have h0 := prepend (f := run_root_3_7) ok_root_3_7_0 h1
  exact h0

noncomputable def run_root_3_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_7.v).add T3_3.v).add T4_8.v).add v.v) T1_10 T2_7 T3_3 T4_8 v

theorem ok_root_3_8_0 : run_root_3_8 T5_0 suffix9826 = some suffix9832 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_8 T5_0 ([0, 4402516973305468658, 3862288218978673842, 4607692434633205106, 4610132194311570978, 4608166138887538410] ++ tail) = some tail from by
      intro tail
      rfl) suffix9832
  | decide +kernel

theorem ok_root_3_8_1 : run_root_3_8 T5_1 suffix9832 = some suffix9832 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_8 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9832
  | decide +kernel

theorem ok_root_3_8_2 : run_root_3_8 T5_2 suffix9832 = some suffix9832 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_8 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9832
  | decide +kernel

theorem ok_root_3_8_3 : run_root_3_8 T5_3 suffix9832 = some suffix9832 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_8 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9832
  | decide +kernel

theorem ok_root_3_8_4 : run_root_3_8 T5_4 suffix9832 = some suffix9832 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_8 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9832
  | decide +kernel

theorem ok_root_3_8_5 : run_root_3_8 T5_5 suffix9832 = some suffix9832 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_8 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9832
  | decide +kernel

theorem ok_root_3_8_6 : run_root_3_8 T5_6 suffix9832 = some suffix9832 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_8 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9832
  | decide +kernel

theorem ok_root_3_8_7 : run_root_3_8 T5_7 suffix9832 = some suffix9832 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_8 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9832
  | decide +kernel

theorem ok_root_3_8_8 : run_root_3_8 T5_8 suffix9832 = some suffix9832 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_8 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9832
  | decide +kernel

theorem ok_root_3_8_9 : run_root_3_8 T5_9 suffix9832 = some suffix9833 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_8 T5_9 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9833
  | decide +kernel

theorem ok_root_3_8_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_8.l.v).add T5_10.l.v) T1_10.l T2_7.l T3_3.l T4_8.l T5_10.l suffix9834 = some suffix9834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_8.l.v).add T5_10.l.v) T1_10.l T2_7.l T3_3.l T4_8.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9834
  | decide +kernel

theorem ok_root_3_8_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_8.l.v).add T5_10.r.v) T1_10.l T2_7.l T3_3.l T4_8.l T5_10.r suffix9834 = some suffix9835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_8.l.v).add T5_10.r.v) T1_10.l T2_7.l T3_3.l T4_8.l T5_10.r ([2877215229235151390] ++ tail) = some tail from by
      intro tail
      rfl) suffix9835
  | decide +kernel

theorem ok_root_3_8_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_8.r.v).add T5_10.l.v) T1_10.l T2_7.l T3_3.l T4_8.r T5_10.l suffix9835 = some suffix9835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_8.r.v).add T5_10.l.v) T1_10.l T2_7.l T3_3.l T4_8.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9835
  | decide +kernel

theorem ok_root_3_8_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_8.r.v).add T5_10.r.v) T1_10.l T2_7.l T3_3.l T4_8.r T5_10.r suffix9835 = some suffix9836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_8.r.v).add T5_10.r.v) T1_10.l T2_7.l T3_3.l T4_8.r T5_10.r ([2624802543446140338] ++ tail) = some tail from by
      intro tail
      rfl) suffix9836
  | decide +kernel

theorem ok_root_3_8_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_8.l.v).add T5_10.l.v) T1_10.l T2_7.l T3_3.r T4_8.l T5_10.l suffix9836 = some suffix9836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_8.l.v).add T5_10.l.v) T1_10.l T2_7.l T3_3.r T4_8.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9836
  | decide +kernel

theorem ok_root_3_8_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_8.l.v).add T5_10.r.v) T1_10.l T2_7.l T3_3.r T4_8.l T5_10.r suffix9836 = some suffix9836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_8.l.v).add T5_10.r.v) T1_10.l T2_7.l T3_3.r T4_8.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9836
  | decide +kernel

theorem ok_root_3_8_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_8.r.v).add T5_10.l.v) T1_10.l T2_7.l T3_3.r T4_8.r T5_10.l suffix9836 = some suffix9836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_8.r.v).add T5_10.l.v) T1_10.l T2_7.l T3_3.r T4_8.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9836
  | decide +kernel

theorem ok_root_3_8_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_8.r.v).add T5_10.r.v) T1_10.l T2_7.l T3_3.r T4_8.r T5_10.r suffix9836 = some suffix9836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_8.r.v).add T5_10.r.v) T1_10.l T2_7.l T3_3.r T4_8.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9836
  | decide +kernel

theorem ok_root_3_8_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_8.l.v).add T5_10.l.v) T1_10.l T2_7.r T3_3.l T4_8.l T5_10.l suffix9836 = some suffix9837 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_8.l.v).add T5_10.l.v) T1_10.l T2_7.r T3_3.l T4_8.l T5_10.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix9837
  | decide +kernel

theorem ok_root_3_8_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_8.l.v).add T5_10.r.v) T1_10.l T2_7.r T3_3.l T4_8.l T5_10.r suffix9837 = some suffix9852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_8.l.v).add T5_10.r.v) T1_10.l T2_7.r T3_3.l T4_8.l T5_10.r ([0, 13, 13, 13, 2759892940613764054, 13, 2444737723603584306, 13, 13, 13, 2723705814071010642, 13, 2417584184611423890, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix9852
  | decide +kernel

theorem ok_root_3_8_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_8.r.v).add T5_10.l.v) T1_10.l T2_7.r T3_3.l T4_8.r T5_10.l suffix9852 = some suffix9852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_8.r.v).add T5_10.l.v) T1_10.l T2_7.r T3_3.l T4_8.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9852
  | decide +kernel

theorem ok_root_3_8_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_8.r.v).add T5_10.r.v) T1_10.l T2_7.r T3_3.l T4_8.r T5_10.r suffix9852 = some suffix9853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_8.r.v).add T5_10.r.v) T1_10.l T2_7.r T3_3.l T4_8.r T5_10.r ([2561488266022905794] ++ tail) = some tail from by
      intro tail
      rfl) suffix9853
  | decide +kernel

theorem ok_root_3_8_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_8.l.v).add T5_10.l.v) T1_10.l T2_7.r T3_3.r T4_8.l T5_10.l suffix9853 = some suffix9853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_8.l.v).add T5_10.l.v) T1_10.l T2_7.r T3_3.r T4_8.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9853
  | decide +kernel

theorem ok_root_3_8_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_8.l.v).add T5_10.r.v) T1_10.l T2_7.r T3_3.r T4_8.l T5_10.r suffix9853 = some suffix9854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_8.l.v).add T5_10.r.v) T1_10.l T2_7.r T3_3.r T4_8.l T5_10.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix9854
  | decide +kernel

theorem ok_root_3_8_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_8.r.v).add T5_10.l.v) T1_10.l T2_7.r T3_3.r T4_8.r T5_10.l suffix9854 = some suffix9854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_8.r.v).add T5_10.l.v) T1_10.l T2_7.r T3_3.r T4_8.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9854
  | decide +kernel

theorem ok_root_3_8_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_8.r.v).add T5_10.r.v) T1_10.l T2_7.r T3_3.r T4_8.r T5_10.r suffix9854 = some suffix9855 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_8.r.v).add T5_10.r.v) T1_10.l T2_7.r T3_3.r T4_8.r T5_10.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix9855
  | decide +kernel

theorem ok_root_3_8_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_8.l.v).add T5_10.l.v) T1_10.r T2_7.l T3_3.l T4_8.l T5_10.l suffix9855 = some suffix9855 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_8.l.v).add T5_10.l.v) T1_10.r T2_7.l T3_3.l T4_8.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9855
  | decide +kernel

theorem ok_root_3_8_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_8.l.v).add T5_10.r.v) T1_10.r T2_7.l T3_3.l T4_8.l T5_10.r suffix9855 = some suffix9865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_8.l.v).add T5_10.r.v) T1_10.r T2_7.l T3_3.l T4_8.l T5_10.r ([0, 2832223788143464454, 2490028806336602670, 2778408715952435294, 2238179070530646686, 3138283407343095814, 2112184065698902286, 2454203142841806854, 1670831997011579702, 2994054496418852870] ++ tail) = some tail from by
      intro tail
      rfl) suffix9865
  | decide +kernel

theorem ok_root_3_8_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_8.r.v).add T5_10.l.v) T1_10.r T2_7.l T3_3.l T4_8.r T5_10.l suffix9865 = some suffix9865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_8.r.v).add T5_10.l.v) T1_10.r T2_7.l T3_3.l T4_8.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9865
  | decide +kernel

theorem ok_root_3_8_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_8.r.v).add T5_10.r.v) T1_10.r T2_7.l T3_3.l T4_8.r T5_10.r suffix9865 = some suffix9866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_8.r.v).add T5_10.r.v) T1_10.r T2_7.l T3_3.l T4_8.r T5_10.r ([2157219940597560970] ++ tail) = some tail from by
      intro tail
      rfl) suffix9866
  | decide +kernel

theorem ok_root_3_8_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_8.l.v).add T5_10.l.v) T1_10.r T2_7.l T3_3.r T4_8.l T5_10.l suffix9866 = some suffix9866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_8.l.v).add T5_10.l.v) T1_10.r T2_7.l T3_3.r T4_8.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9866
  | decide +kernel

theorem ok_root_3_8_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_8.l.v).add T5_10.r.v) T1_10.r T2_7.l T3_3.r T4_8.l T5_10.r suffix9866 = some suffix9867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_8.l.v).add T5_10.r.v) T1_10.r T2_7.l T3_3.r T4_8.l T5_10.r ([3327381780707647494] ++ tail) = some tail from by
      intro tail
      rfl) suffix9867
  | decide +kernel

theorem ok_root_3_8_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_8.r.v).add T5_10.l.v) T1_10.r T2_7.l T3_3.r T4_8.r T5_10.l suffix9867 = some suffix9867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_8.r.v).add T5_10.l.v) T1_10.r T2_7.l T3_3.r T4_8.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9867
  | decide +kernel

theorem ok_root_3_8_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_8.r.v).add T5_10.r.v) T1_10.r T2_7.l T3_3.r T4_8.r T5_10.r suffix9867 = some suffix9867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_8.r.v).add T5_10.r.v) T1_10.r T2_7.l T3_3.r T4_8.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9867
  | decide +kernel

theorem ok_root_3_8_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_8.l.v).add T5_10.l.v) T1_10.r T2_7.r T3_3.l T4_8.l T5_10.l suffix9867 = some suffix9868 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_8.l.v).add T5_10.l.v) T1_10.r T2_7.r T3_3.l T4_8.l T5_10.l ([2084326607965275578] ++ tail) = some tail from by
      intro tail
      rfl) suffix9868
  | decide +kernel

theorem ok_root_3_8_10_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.l.l T5_10.r.l suffix9869 = some suffix9870 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.l.l T5_10.r.l ([2381766493578314718] ++ tail) = some tail from by
      intro tail
      rfl) suffix9870
  | decide +kernel

theorem ok_root_3_8_10_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.l.l T5_10.r.r suffix9870 = some suffix9903 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.l.l T5_10.r.r ([0, 79, 79, 79, 79, 79, 79, 79, 79, 39, 39, 79, 39, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 39, 39, 39, 39, 79, 79, 79, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix9903
  | decide +kernel

theorem ok_root_3_8_10_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.l.r T5_10.r.l suffix9903 = some suffix9904 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.l.r T5_10.r.l ([1949570462772733298] ++ tail) = some tail from by
      intro tail
      rfl) suffix9904
  | decide +kernel

theorem ok_root_3_8_10_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.l.r T5_10.r.r suffix9904 = some suffix9929 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.l.r T5_10.r.r ([0, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 39, 79, 79, 79, 79, 79, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix9929
  | decide +kernel

theorem ok_root_3_8_10_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.l.l T5_10.r.l suffix9929 = some suffix9930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.l.l T5_10.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix9930
  | decide +kernel

theorem ok_root_3_8_10_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.l.l T5_10.r.r suffix9930 = some suffix9931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.l.l T5_10.r.r ([3030108918101303686] ++ tail) = some tail from by
      intro tail
      rfl) suffix9931
  | decide +kernel

theorem ok_root_3_8_10_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.l.r T5_10.r.l suffix9931 = some suffix9932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.l.r T5_10.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix9932
  | decide +kernel

theorem ok_root_3_8_10_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.l.r T5_10.r.r suffix9932 = some suffix9933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.l.r T5_10.r.r ([2687940899361211190] ++ tail) = some tail from by
      intro tail
      rfl) suffix9933
  | decide +kernel

theorem ok_root_3_8_10_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.l.l T5_10.r.l suffix9933 = some suffix9934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.l.l T5_10.r.l ([2309568162190107994] ++ tail) = some tail from by
      intro tail
      rfl) suffix9934
  | decide +kernel

theorem ok_root_3_8_10_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.l.l T5_10.r.r suffix9934 = some suffix9967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.l.l T5_10.r.r ([0, 39, 39, 39, 39, 79, 79, 79, 79, 39, 39, 39, 39, 79, 39, 79, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix9967
  | decide +kernel

theorem ok_root_3_8_10_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.l.r T5_10.r.l suffix9967 = some suffix9968 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.l.r T5_10.r.l ([1895386529940137674] ++ tail) = some tail from by
      intro tail
      rfl) suffix9968
  | decide +kernel

theorem ok_root_3_8_10_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.l.r T5_10.r.r suffix9968 = some suffix10000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.l.r T5_10.r.r ([0, 79, 39, 79, 79, 79, 79, 79, 79, 39, 39, 79, 79, 79, 79, 79, 39, 39, 79, 39, 79, 39, 79, 79, 39, 39, 39, 39, 39, 39, 79, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix10000
  | decide +kernel

theorem ok_root_3_8_10_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.l.l T5_10.r.l suffix10000 = some suffix10001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.l.l T5_10.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix10001
  | decide +kernel

theorem ok_root_3_8_10_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.l.l T5_10.r.r suffix10001 = some suffix10002 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.l.l T5_10.r.r ([2930862600661418830] ++ tail) = some tail from by
      intro tail
      rfl) suffix10002
  | decide +kernel

theorem ok_root_3_8_10_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.l.r T5_10.r.l suffix10002 = some suffix10003 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.l.r T5_10.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix10003
  | decide +kernel

theorem ok_root_3_8_10_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.l.r T5_10.r.r suffix10003 = some suffix10004 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.l.r T5_10.r.r ([2570688979534202082] ++ tail) = some tail from by
      intro tail
      rfl) suffix10004
  | decide +kernel

theorem ok_root_3_8_10_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_8.l.l T5_10.r.l suffix10004 = some suffix10005 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_8.l.l T5_10.r.l ([1931925499868812022] ++ tail) = some tail from by
      intro tail
      rfl) suffix10005
  | decide +kernel

theorem ok_root_3_8_10_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_8.l.l T5_10.r.r suffix10005 = some suffix10038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_8.l.l T5_10.r.r ([0, 2355263864665796846, 39, 79, 79, 79, 79, 79, 79, 39, 39, 39, 39, 79, 39, 79, 39, 2031102023197257934, 2345835641436106910, 1463666337010987846, 1661614039144329878, 2580136514901766150, 2813884405984751622, 2058141084415889622, 79, 39, 39, 39, 39, 2499317557257523206, 39, 1923032889771594230, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix10038
  | decide +kernel

theorem ok_root_3_8_10_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_8.l.r T5_10.r.l suffix10038 = some suffix10039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_8.l.r T5_10.r.l ([1220471348077417930] ++ tail) = some tail from by
      intro tail
      rfl) suffix10039
  | decide +kernel

theorem ok_root_3_8_10_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_8.l.r T5_10.r.r suffix10039 = some suffix10068 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_8.l.r T5_10.r.r ([0, 17, 79, 79, 79, 79, 79, 39, 39, 17, 79, 79, 79, 79, 79, 1008802989277312298, 1053839298609960082, 17, 1571752573591646966, 79, 9, 39, 39, 17, 459364105194944402, 1427637205437256714, 79, 1017809853968946602, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix10068
  | decide +kernel

theorem ok_root_3_8_10_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_8.l.l T5_10.r.l suffix10068 = some suffix10069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_8.l.l T5_10.r.l ([2625048834168942998] ++ tail) = some tail from by
      intro tail
      rfl) suffix10069
  | decide +kernel

theorem ok_root_3_8_10_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_8.l.l T5_10.r.r suffix10069 = some suffix10070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_8.l.l T5_10.r.r ([2994247469651775494] ++ tail) = some tail from by
      intro tail
      rfl) suffix10070
  | decide +kernel

theorem ok_root_3_8_10_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_8.l.r T5_10.r.l suffix10070 = some suffix10071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_8.l.r T5_10.r.l ([2120830393580131214] ++ tail) = some tail from by
      intro tail
      rfl) suffix10071
  | decide +kernel

theorem ok_root_3_8_10_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_8.l.r T5_10.r.r suffix10071 = some suffix10072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_8.l.r T5_10.r.r ([2409254283409609166] ++ tail) = some tail from by
      intro tail
      rfl) suffix10072
  | decide +kernel

theorem ok_root_3_8_10_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_8.l.l T5_10.r.l suffix10072 = some suffix10073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_8.l.l T5_10.r.l ([1841572032646169882] ++ tail) = some tail from by
      intro tail
      rfl) suffix10073
  | decide +kernel

theorem ok_root_3_8_10_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_8.l.l T5_10.r.r suffix10073 = some suffix10106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_8.l.l T5_10.r.r ([0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix10106
  | decide +kernel

theorem ok_root_3_8_10_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_8.l.r T5_10.r.l suffix10106 = some suffix10107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_8.l.r T5_10.r.l ([1044795538138728306] ++ tail) = some tail from by
      intro tail
      rfl) suffix10107
  | decide +kernel

theorem ok_root_3_8_10_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_8.l.r T5_10.r.r suffix10107 = some suffix10140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_8.l.r T5_10.r.r ([0, 39, 39, 39, 39, 39, 39, 79, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 891708910068668090, 39, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix10140
  | decide +kernel

theorem ok_root_3_8_10_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_8.l.l T5_10.r.l suffix10140 = some suffix10141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_8.l.l T5_10.r.l ([2480757724374934374] ++ tail) = some tail from by
      intro tail
      rfl) suffix10141
  | decide +kernel

theorem ok_root_3_8_10_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_8.l.l T5_10.r.r suffix10141 = some suffix10174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_8.l.l T5_10.r.r ([0, 79, 79, 79, 79, 3048096928315138278, 79, 79, 79, 2777863358574617286, 39, 79, 39, 2957954567111418342, 79, 79, 79, 2787204808924524662, 79, 2346089539786068406, 39, 3012173787215163398, 79, 2715182399233519798, 79, 959, 39, 39, 39, 2940089701994901734, 3282082021944438790, 959, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix10174
  | decide +kernel

theorem ok_root_3_8_10_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_8.l.r T5_10.r.l suffix10174 = some suffix10175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_8.l.r T5_10.r.l ([1985546483099551042] ++ tail) = some tail from by
      intro tail
      rfl) suffix10175
  | decide +kernel

theorem ok_root_3_8_10_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_8.l.r T5_10.r.r suffix10175 = some suffix10207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_8.l.r T5_10.r.r ([0, 79, 79, 79, 79, 79, 79, 79, 79, 39, 79, 79, 79, 79, 79, 79, 79, 79, 1400615333163971770, 79, 2328066345175175622, 79, 1904939086292308718, 79, 959, 39, 1274514389263697362, 39, 959, 79, 1814735152558945338, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix10207
  | decide +kernel

theorem ok_root_3_8_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_8.l.v).add T5_10.r.v) T1_10.r T2_7.r T3_3.l T4_8.l T5_10.r suffix9868 = some suffix10207 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_7.r T3_3.l T4_8.l T5_10.r suffix9869 = some suffix10207
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10004)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9933)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9929)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9903)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9870)
            · exact ok_root_3_8_10_b25_b0
            · exact ok_root_3_8_10_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9904)
            · exact ok_root_3_8_10_b25_b2
            · exact ok_root_3_8_10_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9931)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9930)
            · exact ok_root_3_8_10_b25_b4
            · exact ok_root_3_8_10_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9932)
            · exact ok_root_3_8_10_b25_b6
            · exact ok_root_3_8_10_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10000)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9967)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9934)
            · exact ok_root_3_8_10_b25_b8
            · exact ok_root_3_8_10_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9968)
            · exact ok_root_3_8_10_b25_b10
            · exact ok_root_3_8_10_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10002)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10001)
            · exact ok_root_3_8_10_b25_b12
            · exact ok_root_3_8_10_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10003)
            · exact ok_root_3_8_10_b25_b14
            · exact ok_root_3_8_10_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10072)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10068)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10038)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10005)
            · exact ok_root_3_8_10_b25_b16
            · exact ok_root_3_8_10_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10039)
            · exact ok_root_3_8_10_b25_b18
            · exact ok_root_3_8_10_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10070)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10069)
            · exact ok_root_3_8_10_b25_b20
            · exact ok_root_3_8_10_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10071)
            · exact ok_root_3_8_10_b25_b22
            · exact ok_root_3_8_10_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10140)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10073)
            · exact ok_root_3_8_10_b25_b24
            · exact ok_root_3_8_10_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10107)
            · exact ok_root_3_8_10_b25_b26
            · exact ok_root_3_8_10_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10174)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10141)
            · exact ok_root_3_8_10_b25_b28
            · exact ok_root_3_8_10_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10175)
            · exact ok_root_3_8_10_b25_b30
            · exact ok_root_3_8_10_b25_b31

theorem ok_root_3_8_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_8.r.v).add T5_10.l.v) T1_10.r T2_7.r T3_3.l T4_8.r T5_10.l suffix10207 = some suffix10207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_8.r.v).add T5_10.l.v) T1_10.r T2_7.r T3_3.l T4_8.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10207
  | decide +kernel

theorem ok_root_3_8_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_8.r.v).add T5_10.r.v) T1_10.r T2_7.r T3_3.l T4_8.r T5_10.r suffix10207 = some suffix10217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_8.r.v).add T5_10.r.v) T1_10.r T2_7.r T3_3.l T4_8.r T5_10.r ([0, 1616594361173755538, 2327758482120033490, 1553350452662331466, 2210524154512615010, 774615585508194290, 1715867212196541642, 468370253381585298, 450356180895287850, 1481521556297295626] ++ tail) = some tail from by
      intro tail
      rfl) suffix10217
  | decide +kernel

theorem ok_root_3_8_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_8.l.v).add T5_10.l.v) T1_10.r T2_7.r T3_3.r T4_8.l T5_10.l suffix10217 = some suffix10218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_8.l.v).add T5_10.l.v) T1_10.r T2_7.r T3_3.r T4_8.l T5_10.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix10218
  | decide +kernel

theorem ok_root_3_8_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_8.l.v).add T5_10.r.v) T1_10.r T2_7.r T3_3.r T4_8.l T5_10.r suffix10218 = some suffix10229 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_8.l.v).add T5_10.r.v) T1_10.r T2_7.r T3_3.r T4_8.l T5_10.r ([0, 3228161748652302534, 13, 13, 13, 3219119682463305734, 3003289629957066926, 13, 3192115359283921110, 13, 2804928936380670670] ++ tail) = some tail from by
      intro tail
      rfl) suffix10229
  | decide +kernel

theorem ok_root_3_8_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_8.r.v).add T5_10.l.v) T1_10.r T2_7.r T3_3.r T4_8.r T5_10.l suffix10229 = some suffix10229 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_8.r.v).add T5_10.l.v) T1_10.r T2_7.r T3_3.r T4_8.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10229
  | decide +kernel

theorem ok_root_3_8_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_8.r.v).add T5_10.r.v) T1_10.r T2_7.r T3_3.r T4_8.r T5_10.r suffix10229 = some suffix10232 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_8.r.v).add T5_10.r.v) T1_10.r T2_7.r T3_3.r T4_8.r T5_10.r ([0, 13, 2345720103794836706] ++ tail) = some tail from by
      intro tail
      rfl) suffix10232
  | decide +kernel

theorem ok_root_3_8_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_7.v).add T3_3.v).add T4_8.v).add T5_10.v) T1_10 T2_7 T3_3 T4_8 T5_10 suffix9833 = some suffix10232 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_7 T3_3 T4_8 T5_10 suffix9834 = some suffix10232
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9855)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9836)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9836)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9835)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9834)
            · exact ok_root_3_8_10_b0
            · exact ok_root_3_8_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9835)
            · exact ok_root_3_8_10_b2
            · exact ok_root_3_8_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9836)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9836)
            · exact ok_root_3_8_10_b4
            · exact ok_root_3_8_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9836)
            · exact ok_root_3_8_10_b6
            · exact ok_root_3_8_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9853)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9852)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9837)
            · exact ok_root_3_8_10_b8
            · exact ok_root_3_8_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9852)
            · exact ok_root_3_8_10_b10
            · exact ok_root_3_8_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9854)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9853)
            · exact ok_root_3_8_10_b12
            · exact ok_root_3_8_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9854)
            · exact ok_root_3_8_10_b14
            · exact ok_root_3_8_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9867)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9866)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9865)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9855)
            · exact ok_root_3_8_10_b16
            · exact ok_root_3_8_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9865)
            · exact ok_root_3_8_10_b18
            · exact ok_root_3_8_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9867)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9866)
            · exact ok_root_3_8_10_b20
            · exact ok_root_3_8_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9867)
            · exact ok_root_3_8_10_b22
            · exact ok_root_3_8_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10217)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9868)
            · exact ok_root_3_8_10_b24
            · exact ok_root_3_8_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10207)
            · exact ok_root_3_8_10_b26
            · exact ok_root_3_8_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10229)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10218)
            · exact ok_root_3_8_10_b28
            · exact ok_root_3_8_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10229)
            · exact ok_root_3_8_10_b30
            · exact ok_root_3_8_10_b31

theorem ok_root_3_8_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_7.l T3_3.l T4_8.l T5_11.l suffix10233 = some suffix10244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_7.l T3_3.l T4_8.l T5_11.l ([0, 3039186486296838782, 2787037683604710374, 3129302905411993606, 3174417620286406830, 3529824231164985350, 2769225595021197990, 3291678336193396934, 3390379356305711110, 3156271280251634046, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix10244
  | decide +kernel

theorem ok_root_3_8_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_7.l T3_3.l T4_8.l T5_11.r suffix10244 = some suffix10246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_7.l T3_3.l T4_8.l T5_11.r ([0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix10246
  | decide +kernel

theorem ok_root_3_8_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_7.l T3_3.l T4_8.r T5_11.l suffix10246 = some suffix10249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_7.l T3_3.l T4_8.r T5_11.l ([0, 2400035978525262930, 2796449502706713366] ++ tail) = some tail from by
      intro tail
      rfl) suffix10249
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_07
