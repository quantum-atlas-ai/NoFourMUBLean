import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell08_08.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_0_6 : run_root_8_0 T5_6 suffix809 = some suffix810 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_6 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix810
  | decide +kernel

theorem ok_root_8_0_7 : run_root_8_0 T5_7 suffix810 = some suffix810 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix810
  | decide +kernel

theorem ok_root_8_0_8 : run_root_8_0 T5_8 suffix810 = some suffix810 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix810
  | decide +kernel

theorem ok_root_8_0_9 : run_root_8_0 T5_9 suffix810 = some suffix810 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix810
  | decide +kernel

theorem ok_root_8_0_10 : run_root_8_0 T5_10 suffix810 = some suffix810 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix810
  | decide +kernel

theorem ok_root_8_0_11 : run_root_8_0 T5_11 suffix810 = some suffix810 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix810
  | decide +kernel

theorem ok_root_8_0 : run_root_8 T4_0 suffix386 = some suffix810 := by
  have h12 : allH [] run_root_8_0 suffix810 = some suffix810 := rfl
  have h11 := prepend (f := run_root_8_0) ok_root_8_0_11 h12
  have h10 := prepend (f := run_root_8_0) ok_root_8_0_10 h11
  have h9 := prepend (f := run_root_8_0) ok_root_8_0_9 h10
  have h8 := prepend (f := run_root_8_0) ok_root_8_0_8 h9
  have h7 := prepend (f := run_root_8_0) ok_root_8_0_7 h8
  have h6 := prepend (f := run_root_8_0) ok_root_8_0_6 h7
  have h5 := prepend (f := run_root_8_0) ok_root_8_0_5 h6
  have h4 := prepend (f := run_root_8_0) ok_root_8_0_4 h5
  have h3 := prepend (f := run_root_8_0) ok_root_8_0_3 h4
  have h2 := prepend (f := run_root_8_0) ok_root_8_0_2 h3
  have h1 := prepend (f := run_root_8_0) ok_root_8_0_1 h2
  have h0 := prepend (f := run_root_8_0) ok_root_8_0_0 h1
  exact h0

theorem ok_root_8_1 : run_root_8 T4_1 suffix810 = some suffix812 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix812
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix812 = some suffix812 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix812
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix812 = some suffix812 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix812
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix812 = some suffix812 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix812
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix812 = some suffix812 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix812
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix812 = some suffix812 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix812
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix812 = some suffix812 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix812
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix812 = some suffix812 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix812
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix812 = some suffix812 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix812
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix812 = some suffix820 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([0, 9, 0, 9, 9, 9, 9, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix820
  | decide +kernel

noncomputable def run_root_8_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_8.v).add T3_8.v).add T4_11.v).add v.v) T1_8 T2_8 T3_8 T4_11 v

theorem ok_root_8_11_0 : run_root_8_11 T5_0 suffix820 = some suffix820 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix820
  | decide +kernel

theorem ok_root_8_11_1 : run_root_8_11 T5_1 suffix820 = some suffix820 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix820
  | decide +kernel

theorem ok_root_8_11_2 : run_root_8_11 T5_2 suffix820 = some suffix820 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix820
  | decide +kernel

theorem ok_root_8_11_3 : run_root_8_11 T5_3 suffix820 = some suffix824 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_3 ([0, 3735589003029804370, 3380173699007444482, 3798665408202928838] ++ tail) = some tail from by
      intro tail
      rfl) suffix824
  | decide +kernel

theorem ok_root_8_11_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_8.l T2_8.l T3_8.l T4_11.l T5_4.l suffix825 = some suffix826 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_8.l T2_8.l T3_8.l T4_11.l T5_4.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix826
  | decide +kernel

theorem ok_root_8_11_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.r.v) T1_8.l T2_8.l T3_8.l T4_11.l T5_4.r suffix826 = some suffix827 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.r.v) T1_8.l T2_8.l T3_8.l T4_11.l T5_4.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix827
  | decide +kernel

theorem ok_root_8_11_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_8.l T2_8.l T3_8.l T4_11.r T5_4.l suffix827 = some suffix827 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_8.l T2_8.l T3_8.l T4_11.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix827
  | decide +kernel

theorem ok_root_8_11_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.r.v) T1_8.l T2_8.l T3_8.l T4_11.r T5_4.r suffix827 = some suffix828 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.r.v) T1_8.l T2_8.l T3_8.l T4_11.r T5_4.r ([2614237359179339538] ++ tail) = some tail from by
      intro tail
      rfl) suffix828
  | decide +kernel

theorem ok_root_8_11_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.r.v).add T4_11.l.v).add T5_4.l.v) T1_8.l T2_8.l T3_8.r T4_11.l T5_4.l suffix828 = some suffix829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.r.v).add T4_11.l.v).add T5_4.l.v) T1_8.l T2_8.l T3_8.r T4_11.l T5_4.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix829
  | decide +kernel

theorem ok_root_8_11_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.r.v).add T4_11.l.v).add T5_4.r.v) T1_8.l T2_8.l T3_8.r T4_11.l T5_4.r suffix829 = some suffix830 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.r.v).add T4_11.l.v).add T5_4.r.v) T1_8.l T2_8.l T3_8.r T4_11.l T5_4.r ([1723351092041869514] ++ tail) = some tail from by
      intro tail
      rfl) suffix830
  | decide +kernel

theorem ok_root_8_11_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.r.v).add T4_11.r.v).add T5_4.l.v) T1_8.l T2_8.l T3_8.r T4_11.r T5_4.l suffix830 = some suffix831 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.r.v).add T4_11.r.v).add T5_4.l.v) T1_8.l T2_8.l T3_8.r T4_11.r T5_4.l ([2677753530281309442] ++ tail) = some tail from by
      intro tail
      rfl) suffix831
  | decide +kernel

theorem ok_root_8_11_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.r.v).add T4_11.r.v).add T5_4.r.v) T1_8.l T2_8.l T3_8.r T4_11.r T5_4.r suffix831 = some suffix840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.r.v).add T4_11.r.v).add T5_4.r.v) T1_8.l T2_8.l T3_8.r T4_11.r T5_4.r ([0, 9, 1767991581957388274, 2587277286822245570, 2235926314646591178, 1858344783193814666, 1453064908864550930, 2281454492697973962, 1885111483238930114] ++ tail) = some tail from by
      intro tail
      rfl) suffix840
  | decide +kernel

theorem ok_root_8_11_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_8.l T2_8.r T3_8.l T4_11.l T5_4.l suffix840 = some suffix840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_8.l T2_8.r T3_8.l T4_11.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix840
  | decide +kernel

theorem ok_root_8_11_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.l.v).add T4_11.l.v).add T5_4.r.v) T1_8.l T2_8.r T3_8.l T4_11.l T5_4.r suffix840 = some suffix840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.l.v).add T4_11.l.v).add T5_4.r.v) T1_8.l T2_8.r T3_8.l T4_11.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix840
  | decide +kernel

theorem ok_root_8_11_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_8.l T2_8.r T3_8.l T4_11.r T5_4.l suffix840 = some suffix840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_8.l T2_8.r T3_8.l T4_11.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix840
  | decide +kernel

theorem ok_root_8_11_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.l.v).add T4_11.r.v).add T5_4.r.v) T1_8.l T2_8.r T3_8.l T4_11.r T5_4.r suffix840 = some suffix840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.l.v).add T4_11.r.v).add T5_4.r.v) T1_8.l T2_8.r T3_8.l T4_11.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix840
  | decide +kernel

theorem ok_root_8_11_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.r.v).add T4_11.l.v).add T5_4.l.v) T1_8.l T2_8.r T3_8.r T4_11.l T5_4.l suffix840 = some suffix840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.r.v).add T4_11.l.v).add T5_4.l.v) T1_8.l T2_8.r T3_8.r T4_11.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix840
  | decide +kernel

theorem ok_root_8_11_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.r.v).add T4_11.l.v).add T5_4.r.v) T1_8.l T2_8.r T3_8.r T4_11.l T5_4.r suffix840 = some suffix840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.r.v).add T4_11.l.v).add T5_4.r.v) T1_8.l T2_8.r T3_8.r T4_11.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix840
  | decide +kernel

theorem ok_root_8_11_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.r.v).add T4_11.r.v).add T5_4.l.v) T1_8.l T2_8.r T3_8.r T4_11.r T5_4.l suffix840 = some suffix840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.r.v).add T4_11.r.v).add T5_4.l.v) T1_8.l T2_8.r T3_8.r T4_11.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix840
  | decide +kernel

theorem ok_root_8_11_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.r.v).add T4_11.r.v).add T5_4.r.v) T1_8.l T2_8.r T3_8.r T4_11.r T5_4.r suffix840 = some suffix840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.r.v).add T4_11.r.v).add T5_4.r.v) T1_8.l T2_8.r T3_8.r T4_11.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix840
  | decide +kernel

theorem ok_root_8_11_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_8.r T2_8.l T3_8.l T4_11.l T5_4.l suffix840 = some suffix847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_8.r T2_8.l T3_8.l T4_11.l T5_4.l ([0, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix847
  | decide +kernel

theorem ok_root_8_11_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.r.v) T1_8.r T2_8.l T3_8.l T4_11.l T5_4.r suffix847 = some suffix880 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.r.v) T1_8.r T2_8.l T3_8.l T4_11.l T5_4.r ([0, 9, 9, 9, 9, 9, 9, 0, 9, 9, 1147, 9, 1147, 1147, 495, 495, 1147, 1147, 495, 495, 1147, 1147, 0, 9, 9, 9, 495, 9, 9, 9, 495, 1676174687049047862, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix880
  | decide +kernel

theorem ok_root_8_11_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_8.r T2_8.l T3_8.l T4_11.r T5_4.l suffix880 = some suffix884 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_8.r T2_8.l T3_8.l T4_11.r T5_4.l ([0, 9, 4355903712183267566, 4598675717209296902] ++ tail) = some tail from by
      intro tail
      rfl) suffix884
  | decide +kernel

theorem ok_root_8_11_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.r.v) T1_8.r T2_8.l T3_8.l T4_11.r T5_4.r suffix884 = some suffix920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.r.v) T1_8.r T2_8.l T3_8.l T4_11.r T5_4.r ([0, 2802992968451257842, 2352475011046754498, 3608262502811988926, 3234050721253697426, 4003708440766572394, 3440758487931448082, 3995018243322316202, 0, 9, 9, 3359694114561157314, 2963403735979100970, 9, 9, 3008897128298309714, 2576551564481047314, 9, 9, 9, 495, 2855290742590176534, 495, 3179549615348194194, 495, 495, 495, 495, 9, 9, 3296643462570150410, 2963377116224326694, 4273924315279918218, 3571362782602832202, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix920
  | decide +kernel

theorem ok_root_8_11_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.r.v).add T4_11.l.v).add T5_4.l.v) T1_8.r T2_8.l T3_8.r T4_11.l T5_4.l suffix920 = some suffix963 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.r.v).add T4_11.l.v).add T5_4.l.v) T1_8.r T2_8.l T3_8.r T4_11.l T5_4.l ([0, 9, 9, 9, 9, 9, 0, 1147, 1147, 1147, 363, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 363, 1147, 1147, 1147, 9, 9, 0, 9, 363, 9, 9, 363, 1147, 1147, 1147, 363, 9, 9, 363, 1147, 363, 9, 363, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix963
  | decide +kernel

theorem ok_root_8_11_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.r.v).add T4_11.l.v).add T5_4.r.v) T1_8.r T2_8.l T3_8.r T4_11.l T5_4.r suffix963 = some suffix1086 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.r.v).add T4_11.l.v).add T5_4.r.v) T1_8.r T2_8.l T3_8.r T4_11.l T5_4.r ([0, 9, 9, 9, 9, 9, 9, 899377258575321522, 9, 9, 9, 0, 9, 1147, 9, 1147, 9, 363, 363, 363, 1147, 1147, 495, 495, 1147, 1147, 363, 363, 1147, 1147, 1147, 363, 363, 0, 9, 9, 9, 9, 9, 9, 363, 9, 9, 9, 9, 9, 9, 495, 807732024429580286, 9, 9, 363, 7032120230621126, 9, 9, 9, 9, 9, 363, 9, 9, 9, 0, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 1147, 9, 363, 363, 9, 363, 363, 363, 0, 9, 9, 363, 363, 9, 9, 363, 363, 363, 9, 363, 363, 9, 7708453613202830, 363, 363, 363, 7906056623901894, 363, 363, 9, 9, 363, 363, 9, 9, 363, 363, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1086
  | decide +kernel

theorem ok_root_8_11_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.r.v).add T4_11.r.v).add T5_4.l.v) T1_8.r T2_8.l T3_8.r T4_11.r T5_4.l suffix1086 = some suffix1130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.r.v).add T4_11.r.v).add T5_4.l.v) T1_8.r T2_8.l T3_8.r T4_11.r T5_4.l ([0, 2776621779060028302, 3298669951652458830, 2416782151916590014, 2884883774426837446, 9, 3636580206237446174, 3483326212107923822, 3888227863672770566, 3173245628427792606, 0, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 1147, 363, 9, 363, 9, 363, 363, 363, 3380164869587070982, 3317070657254060134, 9, 9, 3343310218044863238] ++ tail) = some tail from by
      intro tail
      rfl) suffix1130
  | decide +kernel

theorem ok_root_8_11_4_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.l T3_8.r.l T4_11.r.l T5_4.r.l suffix1131 = some suffix1132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.l T3_8.r.l T4_11.r.l T5_4.r.l ([2335233994414044642] ++ tail) = some tail from by
      intro tail
      rfl) suffix1132
  | decide +kernel

theorem ok_root_8_11_4_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.l T3_8.r.l T4_11.r.l T5_4.r.r suffix1132 = some suffix1133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.l T3_8.r.l T4_11.r.l T5_4.r.r ([1821797484837550186] ++ tail) = some tail from by
      intro tail
      rfl) suffix1133
  | decide +kernel

theorem ok_root_8_11_4_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.l T3_8.r.l T4_11.r.r T5_4.r.l suffix1133 = some suffix1134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.l T3_8.r.l T4_11.r.r T5_4.r.l ([2992231967702635422] ++ tail) = some tail from by
      intro tail
      rfl) suffix1134
  | decide +kernel

theorem ok_root_8_11_4_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.l T3_8.r.l T4_11.r.r T5_4.r.r suffix1134 = some suffix1135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.l T3_8.r.l T4_11.r.r T5_4.r.r ([2532636468068964058] ++ tail) = some tail from by
      intro tail
      rfl) suffix1135
  | decide +kernel

theorem ok_root_8_11_4_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.l T3_8.r.r T4_11.r.l T5_4.r.l suffix1135 = some suffix1136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.l T3_8.r.r T4_11.r.l T5_4.r.l ([1921386347524355594] ++ tail) = some tail from by
      intro tail
      rfl) suffix1136
  | decide +kernel

theorem ok_root_8_11_4_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.l T3_8.r.r T4_11.r.l T5_4.r.r suffix1136 = some suffix1137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.l T3_8.r.r T4_11.r.l T5_4.r.r ([1362975384260606058] ++ tail) = some tail from by
      intro tail
      rfl) suffix1137
  | decide +kernel

theorem ok_root_8_11_4_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.l T3_8.r.r T4_11.r.r T5_4.r.l suffix1137 = some suffix1138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.l T3_8.r.r T4_11.r.r T5_4.r.l ([2506546495956620198] ++ tail) = some tail from by
      intro tail
      rfl) suffix1138
  | decide +kernel

theorem ok_root_8_11_4_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.l T3_8.r.r T4_11.r.r T5_4.r.r suffix1138 = some suffix1171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.l T3_8.r.r T4_11.r.r T5_4.r.r ([0, 1471, 1471, 1471, 1471, 1759239237472523810, 1480007376151467914, 1471, 1471, 9, 1767719070577449002, 2370937529264797170, 2136697692342253402, 1804064264952477410, 1560869979563579410, 2137110786592069090, 1893890117219030842, 363, 363, 363, 1471, 363, 363, 363, 363, 363, 363, 363, 1471, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix1171
  | decide +kernel

theorem ok_root_8_11_4_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.r T3_8.r.l T4_11.r.l T5_4.r.l suffix1171 = some suffix1172 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.r T3_8.r.l T4_11.r.l T5_4.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1172
  | decide +kernel

theorem ok_root_8_11_4_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.r T3_8.r.l T4_11.r.l T5_4.r.r suffix1172 = some suffix1173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.r T3_8.r.l T4_11.r.l T5_4.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1173
  | decide +kernel

theorem ok_root_8_11_4_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.r T3_8.r.l T4_11.r.r T5_4.r.l suffix1173 = some suffix1173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.r T3_8.r.l T4_11.r.r T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1173
  | decide +kernel

theorem ok_root_8_11_4_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.r T3_8.r.l T4_11.r.r T5_4.r.r suffix1173 = some suffix1174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.r T3_8.r.l T4_11.r.r T5_4.r.r ([2568304711173138578] ++ tail) = some tail from by
      intro tail
      rfl) suffix1174
  | decide +kernel

theorem ok_root_8_11_4_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.r T3_8.r.r T4_11.r.l T5_4.r.l suffix1174 = some suffix1175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.r T3_8.r.r T4_11.r.l T5_4.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1175
  | decide +kernel

theorem ok_root_8_11_4_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.r T3_8.r.r T4_11.r.l T5_4.r.r suffix1175 = some suffix1176 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.r T3_8.r.r T4_11.r.l T5_4.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1176
  | decide +kernel

theorem ok_root_8_11_4_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.r T3_8.r.r T4_11.r.r T5_4.r.l suffix1176 = some suffix1177 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.r T3_8.r.r T4_11.r.r T5_4.r.l ([2461044555860416034] ++ tail) = some tail from by
      intro tail
      rfl) suffix1177
  | decide +kernel

theorem ok_root_8_11_4_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.r T3_8.r.r T4_11.r.r T5_4.r.r suffix1177 = some suffix1178 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.r T3_8.r.r T4_11.r.r T5_4.r.r ([2055685581118330922] ++ tail) = some tail from by
      intro tail
      rfl) suffix1178
  | decide +kernel

theorem ok_root_8_11_4_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.l T3_8.r.l T4_11.r.l T5_4.r.l suffix1178 = some suffix1211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.l T3_8.r.l T4_11.r.l T5_4.r.l ([0, 363, 363, 363, 363, 363, 363, 363, 363, 1147, 9, 9, 9, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 1147, 1147, 1147, 363, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix1211
  | decide +kernel

theorem ok_root_8_11_4_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.l T3_8.r.l T4_11.r.l T5_4.r.r suffix1211 = some suffix1244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.l T3_8.r.l T4_11.r.l T5_4.r.r ([0, 1893336530293836018, 1352773020160551938, 2514244172566779842, 2054714549351058170, 363, 363, 363, 363, 9, 9, 9, 2180630621005835082, 363, 9, 363, 363, 495, 495, 363, 495, 363, 363, 363, 363, 1147, 1937295504225766894, 3017622852953238050, 2576296478164495558, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix1244
  | decide +kernel

theorem ok_root_8_11_4_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.l T3_8.r.l T4_11.r.r T5_4.r.l suffix1244 = some suffix1275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.l T3_8.r.l T4_11.r.r T5_4.r.l ([0, 3815704776247603414, 3662208992856994542, 4184678802816602118, 1471, 363, 363, 363, 363, 9, 3481810127222592810, 4039737563353019366, 363, 363, 3788564517076594998, 363, 4472689242475761670, 363, 4580643499354238982, 4517118454950355606, 363, 363, 363, 363, 1147, 3904629377466058170, 4057751456041215250, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix1275
  | decide +kernel

theorem ok_root_8_11_4_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.l T3_8.r.l T4_11.r.r T5_4.r.r suffix1275 = some suffix1308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.l T3_8.r.l T4_11.r.r T5_4.r.r ([0, 1471, 1471, 1471, 1471, 363, 363, 363, 1471, 3143908359995713490, 2756598792401906258, 3616399190108350146, 3260614828454144322, 363, 363, 363, 1471, 495, 495, 1471, 1471, 363, 363, 363, 363, 3463276640084183226, 3080470697862368066, 3688456312617682858, 3377707964358396386, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix1308
  | decide +kernel

theorem ok_root_8_11_4_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.l T3_8.r.r T4_11.r.l T5_4.r.l suffix1308 = some suffix1341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.l T3_8.r.r T4_11.r.l T5_4.r.l ([0, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix1341
  | decide +kernel

theorem ok_root_8_11_4_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.l T3_8.r.r T4_11.r.l T5_4.r.r suffix1341 = some suffix1374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.l T3_8.r.r T4_11.r.l T5_4.r.r ([0, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix1374
  | decide +kernel

theorem ok_root_8_11_4_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.l T3_8.r.r T4_11.r.r T5_4.r.l suffix1374 = some suffix1407 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.l T3_8.r.r T4_11.r.r T5_4.r.l ([0, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix1407
  | decide +kernel

theorem ok_root_8_11_4_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.l T3_8.r.r T4_11.r.r T5_4.r.r suffix1407 = some suffix1440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.l T3_8.r.r T4_11.r.r T5_4.r.r ([0, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix1440
  | decide +kernel

theorem ok_root_8_11_4_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.r T3_8.r.l T4_11.r.l T5_4.r.l suffix1440 = some suffix1441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.r T3_8.r.l T4_11.r.l T5_4.r.l ([2865471831935985770] ++ tail) = some tail from by
      intro tail
      rfl) suffix1441
  | decide +kernel

theorem ok_root_8_11_4_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.r T3_8.r.l T4_11.r.l T5_4.r.r suffix1441 = some suffix1442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.r T3_8.r.l T4_11.r.l T5_4.r.r ([2324772102619786270] ++ tail) = some tail from by
      intro tail
      rfl) suffix1442
  | decide +kernel

theorem ok_root_8_11_4_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.r T3_8.r.l T4_11.r.r T5_4.r.l suffix1442 = some suffix1443 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.r T3_8.r.l T4_11.r.r T5_4.r.l ([3787641459741742690] ++ tail) = some tail from by
      intro tail
      rfl) suffix1443
  | decide +kernel

theorem ok_root_8_11_4_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.r T3_8.r.l T4_11.r.r T5_4.r.r suffix1443 = some suffix1444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.r T3_8.r.l T4_11.r.r T5_4.r.r ([3206571666924784242] ++ tail) = some tail from by
      intro tail
      rfl) suffix1444
  | decide +kernel

theorem ok_root_8_11_4_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.r T3_8.r.r T4_11.r.l T5_4.r.l suffix1444 = some suffix1445 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.r T3_8.r.r T4_11.r.l T5_4.r.l ([2199835816127289402] ++ tail) = some tail from by
      intro tail
      rfl) suffix1445
  | decide +kernel

theorem ok_root_8_11_4_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.r T3_8.r.r T4_11.r.l T5_4.r.r suffix1445 = some suffix1446 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.r T3_8.r.r T4_11.r.l T5_4.r.r ([1542301792265268026] ++ tail) = some tail from by
      intro tail
      rfl) suffix1446
  | decide +kernel

theorem ok_root_8_11_4_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.r T3_8.r.r T4_11.r.r T5_4.r.l suffix1446 = some suffix1447 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.r T3_8.r.r T4_11.r.r T5_4.r.l ([2919813785390159338] ++ tail) = some tail from by
      intro tail
      rfl) suffix1447
  | decide +kernel

theorem ok_root_8_11_4_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.r T3_8.r.r T4_11.r.r T5_4.r.r suffix1447 = some suffix1448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.r T3_8.r.r T4_11.r.r T5_4.r.r ([2361104004071418282] ++ tail) = some tail from by
      intro tail
      rfl) suffix1448
  | decide +kernel

theorem ok_root_8_11_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.r.v).add T4_11.r.v).add T5_4.r.v) T1_8.r T2_8.l T3_8.r T4_11.r T5_4.r suffix1130 = some suffix1448 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_8.l T3_8.r T4_11.r T5_4.r suffix1131 = some suffix1448
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1178)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1171)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1135)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1133)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1132)
            · exact ok_root_8_11_4_b23_b0
            · exact ok_root_8_11_4_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1134)
            · exact ok_root_8_11_4_b23_b2
            · exact ok_root_8_11_4_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1137)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1136)
            · exact ok_root_8_11_4_b23_b4
            · exact ok_root_8_11_4_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1138)
            · exact ok_root_8_11_4_b23_b6
            · exact ok_root_8_11_4_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1174)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1173)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1172)
            · exact ok_root_8_11_4_b23_b8
            · exact ok_root_8_11_4_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1173)
            · exact ok_root_8_11_4_b23_b10
            · exact ok_root_8_11_4_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1176)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1175)
            · exact ok_root_8_11_4_b23_b12
            · exact ok_root_8_11_4_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1177)
            · exact ok_root_8_11_4_b23_b14
            · exact ok_root_8_11_4_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1440)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1308)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1244)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1211)
            · exact ok_root_8_11_4_b23_b16
            · exact ok_root_8_11_4_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1275)
            · exact ok_root_8_11_4_b23_b18
            · exact ok_root_8_11_4_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1374)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1341)
            · exact ok_root_8_11_4_b23_b20
            · exact ok_root_8_11_4_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1407)
            · exact ok_root_8_11_4_b23_b22
            · exact ok_root_8_11_4_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1442)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1441)
            · exact ok_root_8_11_4_b23_b24
            · exact ok_root_8_11_4_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1443)
            · exact ok_root_8_11_4_b23_b26
            · exact ok_root_8_11_4_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1446)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1445)
            · exact ok_root_8_11_4_b23_b28
            · exact ok_root_8_11_4_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1447)
            · exact ok_root_8_11_4_b23_b30
            · exact ok_root_8_11_4_b23_b31

theorem ok_root_8_11_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_8.r T2_8.r T3_8.l T4_11.l T5_4.l suffix1448 = some suffix1448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_8.r T2_8.r T3_8.l T4_11.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1448
  | decide +kernel

theorem ok_root_8_11_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.l.v).add T4_11.l.v).add T5_4.r.v) T1_8.r T2_8.r T3_8.l T4_11.l T5_4.r suffix1448 = some suffix1448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.l.v).add T4_11.l.v).add T5_4.r.v) T1_8.r T2_8.r T3_8.l T4_11.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1448
  | decide +kernel

theorem ok_root_8_11_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_8.r T2_8.r T3_8.l T4_11.r T5_4.l suffix1448 = some suffix1448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_8.r T2_8.r T3_8.l T4_11.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1448
  | decide +kernel

theorem ok_root_8_11_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.l.v).add T4_11.r.v).add T5_4.r.v) T1_8.r T2_8.r T3_8.l T4_11.r T5_4.r suffix1448 = some suffix1448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.l.v).add T4_11.r.v).add T5_4.r.v) T1_8.r T2_8.r T3_8.l T4_11.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1448
  | decide +kernel

theorem ok_root_8_11_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.r.v).add T4_11.l.v).add T5_4.l.v) T1_8.r T2_8.r T3_8.r T4_11.l T5_4.l suffix1448 = some suffix1449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.r.v).add T4_11.l.v).add T5_4.l.v) T1_8.r T2_8.r T3_8.r T4_11.l T5_4.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1449
  | decide +kernel

theorem ok_root_8_11_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.r.v).add T4_11.l.v).add T5_4.r.v) T1_8.r T2_8.r T3_8.r T4_11.l T5_4.r suffix1449 = some suffix1450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.r.v).add T4_11.l.v).add T5_4.r.v) T1_8.r T2_8.r T3_8.r T4_11.l T5_4.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1450
  | decide +kernel

theorem ok_root_8_11_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.r.v).add T4_11.r.v).add T5_4.l.v) T1_8.r T2_8.r T3_8.r T4_11.r T5_4.l suffix1450 = some suffix1451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.r.v).add T4_11.r.v).add T5_4.l.v) T1_8.r T2_8.r T3_8.r T4_11.r T5_4.l ([3108814959416473970] ++ tail) = some tail from by
      intro tail
      rfl) suffix1451
  | decide +kernel

theorem ok_root_8_11_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.r.v).add T4_11.r.v).add T5_4.r.v) T1_8.r T2_8.r T3_8.r T4_11.r T5_4.r suffix1451 = some suffix1452 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.r.v).add T4_11.r.v).add T5_4.r.v) T1_8.r T2_8.r T3_8.r T4_11.r T5_4.r ([2703438508452498186] ++ tail) = some tail from by
      intro tail
      rfl) suffix1452
  | decide +kernel

theorem ok_root_8_11_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_8.v).add T3_8.v).add T4_11.v).add T5_4.v) T1_8 T2_8 T3_8 T4_11 T5_4 suffix824 = some suffix1452 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_8 T3_8 T4_11 T5_4 suffix825 = some suffix1452
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix828)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix827)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix826)
            · exact ok_root_8_11_4_b0
            · exact ok_root_8_11_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix827)
            · exact ok_root_8_11_4_b2
            · exact ok_root_8_11_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix830)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix829)
            · exact ok_root_8_11_4_b4
            · exact ok_root_8_11_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix831)
            · exact ok_root_8_11_4_b6
            · exact ok_root_8_11_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
            · exact ok_root_8_11_4_b8
            · exact ok_root_8_11_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
            · exact ok_root_8_11_4_b10
            · exact ok_root_8_11_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
            · exact ok_root_8_11_4_b12
            · exact ok_root_8_11_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
            · exact ok_root_8_11_4_b14
            · exact ok_root_8_11_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1448)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix920)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix880)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix847)
            · exact ok_root_8_11_4_b16
            · exact ok_root_8_11_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix884)
            · exact ok_root_8_11_4_b18
            · exact ok_root_8_11_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1086)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix963)
            · exact ok_root_8_11_4_b20
            · exact ok_root_8_11_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1130)
            · exact ok_root_8_11_4_b22
            · exact ok_root_8_11_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1448)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1448)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1448)
            · exact ok_root_8_11_4_b24
            · exact ok_root_8_11_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1448)
            · exact ok_root_8_11_4_b26
            · exact ok_root_8_11_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1450)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1449)
            · exact ok_root_8_11_4_b28
            · exact ok_root_8_11_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1451)
            · exact ok_root_8_11_4_b30
            · exact ok_root_8_11_4_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_08
