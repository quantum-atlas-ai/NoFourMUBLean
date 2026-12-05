import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell00_06.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_5_5 : run_root_2_5 T5_5 suffix1907 = some suffix1938 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_5 ([0, 3128880246253282362, 0, 2210718596373217286, 0, 2841151247136059894, 1759676008471213674, 1948712843485624010, 2470752168784430666, 2363303494316831630, 13, 2489232759901533242, 0, 1400219268762391462, 1688273722835465306, 1553738132258533862, 2246949247787675654, 2210789543873032198, 2427163292213096454, 2345994143453769734, 3881157839352807430, 0, 3273083808108871686, 3272208184779482146, 3426113570141454342, 3718452833899642886, 0, 2930890427003928582, 3038976689094508550, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1938
  | decide +kernel

theorem ok_root_2_5_6 : run_root_2_5 T5_6 suffix1938 = some suffix1938 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1938
  | decide +kernel

theorem ok_root_2_5_7 : run_root_2_5 T5_7 suffix1938 = some suffix1938 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1938
  | decide +kernel

theorem ok_root_2_5_8 : run_root_2_5 T5_8 suffix1938 = some suffix1938 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1938
  | decide +kernel

theorem ok_root_2_5_9 : run_root_2_5 T5_9 suffix1938 = some suffix1938 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1938
  | decide +kernel

theorem ok_root_2_5_10 : run_root_2_5 T5_10 suffix1938 = some suffix1938 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1938
  | decide +kernel

theorem ok_root_2_5_11 : run_root_2_5 T5_11 suffix1938 = some suffix1938 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1938
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix132 = some suffix1938 := by
  have h12 : allH [] run_root_2_5 suffix1938 = some suffix1938 := rfl
  have h11 := prepend (f := run_root_2_5) ok_root_2_5_11 h12
  have h10 := prepend (f := run_root_2_5) ok_root_2_5_10 h11
  have h9 := prepend (f := run_root_2_5) ok_root_2_5_9 h10
  have h8 := prepend (f := run_root_2_5) ok_root_2_5_8 h9
  have h7 := prepend (f := run_root_2_5) ok_root_2_5_7 h8
  have h6 := prepend (f := run_root_2_5) ok_root_2_5_6 h7
  have h5 := prepend (f := run_root_2_5) ok_root_2_5_5 h6
  have h4 := prepend (f := run_root_2_5) ok_root_2_5_4 h5
  have h3 := prepend (f := run_root_2_5) ok_root_2_5_3 h4
  have h2 := prepend (f := run_root_2_5) ok_root_2_5_2 h3
  have h1 := prepend (f := run_root_2_5) ok_root_2_5_1 h2
  have h0 := prepend (f := run_root_2_5) ok_root_2_5_0 h1
  exact h0

theorem ok_root_2_6 : run_root_2 T4_6 suffix1938 = some suffix1946 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([0, 0, 2192424684478693382, 2931015515362936058, 2552923725606215686, 3056478027562303494, 0, 2192230423301533702] ++ tail) = some tail from by
      intro tail
      rfl) suffix1946
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix1946 = some suffix1946 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1946
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix1946 = some suffix1946 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1946
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix1946 = some suffix1946 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1946
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix1946 = some suffix1946 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1946
  | decide +kernel

theorem ok_root_2_11 : run_root_2 T4_11 suffix1946 = some suffix1948 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([2497961053898157158, 2381320978199224006] ++ tail) = some tail from by
      intro tail
      rfl) suffix1948
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix52 = some suffix1948 := by
  have h12 : allH [] run_root_2 suffix1948 = some suffix1948 := rfl
  have h11 := prepend (f := run_root_2) ok_root_2_11 h12
  have h10 := prepend (f := run_root_2) ok_root_2_10 h11
  have h9 := prepend (f := run_root_2) ok_root_2_9 h10
  have h8 := prepend (f := run_root_2) ok_root_2_8 h9
  have h7 := prepend (f := run_root_2) ok_root_2_7 h8
  have h6 := prepend (f := run_root_2) ok_root_2_6 h7
  have h5 := prepend (f := run_root_2) ok_root_2_5 h6
  have h4 := prepend (f := run_root_2) ok_root_2_4 h5
  have h3 := prepend (f := run_root_2) ok_root_2_3 h4
  have h2 := prepend (f := run_root_2) ok_root_2_2 h3
  have h1 := prepend (f := run_root_2) ok_root_2_1 h2
  have h0 := prepend (f := run_root_2) ok_root_2_0 h1
  exact h0

noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_6.v).add T3_3.v).add v.v) T1_0 T2_6 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix1948 = some suffix1949 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1949
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix1949 = some suffix1949 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1949
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix1949 = some suffix1950 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1950
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix1950 = some suffix1952 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([3397622879097604482, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1952
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix1952 = some suffix1958 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([0, 4609152776562768998, 3415874771611560202, 4608633816919361082, 0, 3627262479671043586] ++ tail) = some tail from by
      intro tail
      rfl) suffix1958
  | decide +kernel

noncomputable def run_root_3_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_6.v).add T3_3.v).add T4_5.v).add v.v) T1_0 T2_6 T3_3 T4_5 v

theorem ok_root_3_5_0 : run_root_3_5 T5_0 suffix1958 = some suffix1958 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1958
  | decide +kernel

theorem ok_root_3_5_1 : run_root_3_5 T5_1 suffix1958 = some suffix1958 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1958
  | decide +kernel

theorem ok_root_3_5_2 : run_root_3_5 T5_2 suffix1958 = some suffix1958 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1958
  | decide +kernel

theorem ok_root_3_5_3 : run_root_3_5 T5_3 suffix1958 = some suffix1959 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1959
  | decide +kernel

theorem ok_root_3_5_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_3.l.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_6.l T3_3.l T4_5.l T5_4.l suffix1960 = some suffix1960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_3.l.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_6.l T3_3.l T4_5.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1960
  | decide +kernel

theorem ok_root_3_5_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_3.l.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_6.l T3_3.l T4_5.l T5_4.r suffix1960 = some suffix1961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_3.l.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_6.l T3_3.l T4_5.l T5_4.r ([3782060521057428738] ++ tail) = some tail from by
      intro tail
      rfl) suffix1961
  | decide +kernel

theorem ok_root_3_5_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_3.l.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_6.l T3_3.l T4_5.r T5_4.l suffix1961 = some suffix1961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_3.l.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_6.l T3_3.l T4_5.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1961
  | decide +kernel

theorem ok_root_3_5_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_3.l.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_6.l T3_3.l T4_5.r T5_4.r suffix1961 = some suffix1961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_3.l.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_6.l T3_3.l T4_5.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1961
  | decide +kernel

theorem ok_root_3_5_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_3.r.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_6.l T3_3.r T4_5.l T5_4.l suffix1961 = some suffix1961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_3.r.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_6.l T3_3.r T4_5.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1961
  | decide +kernel

theorem ok_root_3_5_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_3.r.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_6.l T3_3.r T4_5.l T5_4.r suffix1961 = some suffix1961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_3.r.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_6.l T3_3.r T4_5.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1961
  | decide +kernel

theorem ok_root_3_5_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_3.r.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_6.l T3_3.r T4_5.r T5_4.l suffix1961 = some suffix1961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_3.r.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_6.l T3_3.r T4_5.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1961
  | decide +kernel

theorem ok_root_3_5_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_3.r.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_6.l T3_3.r T4_5.r T5_4.r suffix1961 = some suffix1961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_3.r.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_6.l T3_3.r T4_5.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1961
  | decide +kernel

theorem ok_root_3_5_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_3.l.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_6.r T3_3.l T4_5.l T5_4.l suffix1961 = some suffix1961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_3.l.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_6.r T3_3.l T4_5.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1961
  | decide +kernel

theorem ok_root_3_5_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_3.l.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_6.r T3_3.l T4_5.l T5_4.r suffix1961 = some suffix1961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_3.l.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_6.r T3_3.l T4_5.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1961
  | decide +kernel

theorem ok_root_3_5_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_3.l.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_6.r T3_3.l T4_5.r T5_4.l suffix1961 = some suffix1961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_3.l.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_6.r T3_3.l T4_5.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1961
  | decide +kernel

theorem ok_root_3_5_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_3.l.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_6.r T3_3.l T4_5.r T5_4.r suffix1961 = some suffix1961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_3.l.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_6.r T3_3.l T4_5.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1961
  | decide +kernel

theorem ok_root_3_5_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_3.r.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_6.r T3_3.r T4_5.l T5_4.l suffix1961 = some suffix1961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_3.r.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_6.r T3_3.r T4_5.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1961
  | decide +kernel

theorem ok_root_3_5_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_3.r.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_6.r T3_3.r T4_5.l T5_4.r suffix1961 = some suffix1961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_3.r.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_6.r T3_3.r T4_5.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1961
  | decide +kernel

theorem ok_root_3_5_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_3.r.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_6.r T3_3.r T4_5.r T5_4.l suffix1961 = some suffix1961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_3.r.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_6.r T3_3.r T4_5.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1961
  | decide +kernel

theorem ok_root_3_5_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_3.r.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_6.r T3_3.r T4_5.r T5_4.r suffix1961 = some suffix1961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_3.r.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_6.r T3_3.r T4_5.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1961
  | decide +kernel

theorem ok_root_3_5_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_3.l.v).add T4_5.l.v).add T5_4.l.v) T1_0.r T2_6.l T3_3.l T4_5.l T5_4.l suffix1961 = some suffix1999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_3.l.v).add T4_5.l.v).add T5_4.l.v) T1_0.r T2_6.l T3_3.l T4_5.l T5_4.l ([0, 4359279406151771386, 0, 531, 531, 531, 531, 4510719021301111226, 0, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 4610060141811165506, 4527641688578988290, 0, 1079, 531, 531, 531, 531, 1079] ++ tail) = some tail from by
      intro tail
      rfl) suffix1999
  | decide +kernel

theorem ok_root_3_5_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_3.l.v).add T4_5.l.v).add T5_4.r.v) T1_0.r T2_6.l T3_3.l T4_5.l T5_4.r suffix1999 = some suffix2151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_3.l.v).add T4_5.l.v).add T5_4.r.v) T1_0.r T2_6.l T3_3.l T4_5.l T5_4.r ([0, 3399003864247502562, 3737983443924755398, 2832064882440058066, 4610542910802838562, 13, 4611374986603364630, 3818828189832044670, 0, 531, 1079, 1079, 531, 531, 1079, 531, 1079, 1079, 1079, 13, 0, 531, 531, 531, 531, 531, 531, 531, 1079, 531, 531, 1079, 1079, 531, 1079, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 0, 13, 1079, 1079, 13, 1079, 531, 531, 13, 531, 1079, 1079, 531, 1079, 1079, 1079, 1079, 0, 531, 531, 531, 1079, 2642056079423395682, 0, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 3280863539994437370, 0, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 531, 1079, 531, 531, 1079, 1079, 531, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 0, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 3289721205579900714, 0, 1079, 1079, 0, 1079, 1079, 1079, 1079, 1079, 1079] ++ tail) = some tail from by
      intro tail
      rfl) suffix2151
  | decide +kernel

theorem ok_root_3_5_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_3.l.v).add T4_5.r.v).add T5_4.l.v) T1_0.r T2_6.l T3_3.l T4_5.r T5_4.l suffix2151 = some suffix2180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_3.l.v).add T4_5.r.v).add T5_4.l.v) T1_0.r T2_6.l T3_3.l T4_5.r T5_4.l ([0, 3512339523560318098, 3610632371274098554, 0, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 3057194924305900890, 4609246649106401430, 4610629581257913318, 3827284695076733766, 4547477842200319106] ++ tail) = some tail from by
      intro tail
      rfl) suffix2180
  | decide +kernel

theorem ok_root_3_5_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_3.l.v).add T4_5.r.v).add T5_4.r.v) T1_0.r T2_6.l T3_3.l T4_5.r T5_4.r suffix2180 = some suffix2336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_3.l.v).add T4_5.r.v).add T5_4.r.v) T1_0.r T2_6.l T3_3.l T4_5.r T5_4.r ([0, 3328157161425273558, 2859781894717248086, 4107219020193898502, 3436041045692825606, 0, 531, 531, 531, 531, 531, 531, 531, 2355379753775797078, 531, 531, 531, 2751696976200212990, 531, 1079, 3220071886757478862, 2787725747373883950, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 0, 1760903577141629978, 13, 1932040938234434430, 1841968318827582530, 2238285601360564942, 1823953903406715710, 2337365286832099926, 1986084056642261678, 1079, 1905018645092668262, 2400415655778374278, 531, 1201832323541104218, 531, 1301272506908275978, 531, 13, 531, 1391362040018236706, 531, 1481301876782658762, 531, 1625795751630025558, 531, 1079, 2157221018311594758, 1724874900398601086, 2823614021266916214, 2319350699252011670, 0, 531, 531, 531, 531, 531, 531, 531, 2724675180750176950, 2670225566262301882, 2913404427168457874, 2571552123447251742, 0, 1079, 1079, 3746932020247109774, 3247093390351212750, 1079, 1079, 3692818387255066886, 3265107763015418118, 1079, 1079, 4215139680952582150, 3710859036906708998, 1079, 1079, 531, 531, 531, 531, 531, 531, 531, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 0, 1079, 2274314295514296822, 2778718445350371630, 2373393980990017934, 1079, 1079, 2814747225113968998, 2427437150673162686, 1079, 1079, 3229078820303200278, 2769711117481586806, 1079, 1079, 3256100392222138446, 2814747087909990574, 1079, 1079, 1079, 2130199352142533102, 1079, 1079, 1079, 2211264115290739230, 1079, 1079, 1079, 2679638987595976838, 1079, 1079, 1079, 1079, 3782899047046742054, 3075718595174400006, 0, 1079, 1079, 1079, 1079, 1079, 1079, 3809803913091420166, 3665488591228019174, 3319044761426456582] ++ tail) = some tail from by
      intro tail
      rfl) suffix2336
  | decide +kernel

theorem ok_root_3_5_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_3.r.v).add T4_5.l.v).add T5_4.l.v) T1_0.r T2_6.l T3_3.r T4_5.l T5_4.l suffix2336 = some suffix2336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_3.r.v).add T4_5.l.v).add T5_4.l.v) T1_0.r T2_6.l T3_3.r T4_5.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2336
  | decide +kernel

theorem ok_root_3_5_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_3.r.v).add T4_5.l.v).add T5_4.r.v) T1_0.r T2_6.l T3_3.r T4_5.l T5_4.r suffix2336 = some suffix2337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_3.r.v).add T4_5.l.v).add T5_4.r.v) T1_0.r T2_6.l T3_3.r T4_5.l T5_4.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2337
  | decide +kernel

theorem ok_root_3_5_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_3.r.v).add T4_5.r.v).add T5_4.l.v) T1_0.r T2_6.l T3_3.r T4_5.r T5_4.l suffix2337 = some suffix2337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_3.r.v).add T4_5.r.v).add T5_4.l.v) T1_0.r T2_6.l T3_3.r T4_5.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2337
  | decide +kernel

theorem ok_root_3_5_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_3.r.v).add T4_5.r.v).add T5_4.r.v) T1_0.r T2_6.l T3_3.r T4_5.r T5_4.r suffix2337 = some suffix2339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_3.r.v).add T4_5.r.v).add T5_4.r.v) T1_0.r T2_6.l T3_3.r T4_5.r T5_4.r ([0, 4143034611330109446] ++ tail) = some tail from by
      intro tail
      rfl) suffix2339
  | decide +kernel

theorem ok_root_3_5_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_3.l.v).add T4_5.l.v).add T5_4.l.v) T1_0.r T2_6.r T3_3.l T4_5.l T5_4.l suffix2339 = some suffix2340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_3.l.v).add T4_5.l.v).add T5_4.l.v) T1_0.r T2_6.r T3_3.l T4_5.l T5_4.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2340
  | decide +kernel

theorem ok_root_3_5_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_3.l.v).add T4_5.l.v).add T5_4.r.v) T1_0.r T2_6.r T3_3.l T4_5.l T5_4.r suffix2340 = some suffix2353 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_3.l.v).add T4_5.l.v).add T5_4.r.v) T1_0.r T2_6.r T3_3.l T4_5.l T5_4.r ([0, 4052427222087327750, 4608820410694628970, 4609082614938633234, 0, 1079, 1079, 1079, 1079, 4610077328404119678, 4609804494792892710, 4608987090218103654, 4609735281444290726] ++ tail) = some tail from by
      intro tail
      rfl) suffix2353
  | decide +kernel

theorem ok_root_3_5_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_3.l.v).add T4_5.r.v).add T5_4.l.v) T1_0.r T2_6.r T3_3.l T4_5.r T5_4.l suffix2353 = some suffix2354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_3.l.v).add T4_5.r.v).add T5_4.l.v) T1_0.r T2_6.r T3_3.l T4_5.r T5_4.l ([4610352427437675486] ++ tail) = some tail from by
      intro tail
      rfl) suffix2354
  | decide +kernel

theorem ok_root_3_5_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_3.l.v).add T4_5.r.v).add T5_4.r.v) T1_0.r T2_6.r T3_3.l T4_5.r T5_4.r suffix2354 = some suffix2364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_3.l.v).add T4_5.r.v).add T5_4.r.v) T1_0.r T2_6.r T3_3.l T4_5.r T5_4.r ([0, 4610466343522578678, 3872037693527490566, 4106490052909457414, 3444398545378230278, 4610351899614568822, 4052137569115439110, 3584062849995390982, 4051825943870251014, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2364
  | decide +kernel

theorem ok_root_3_5_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.l.v).add T5_4.l.v) T1_0.r T2_6.r T3_3.r T4_5.l T5_4.l suffix2364 = some suffix2364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.l.v).add T5_4.l.v) T1_0.r T2_6.r T3_3.r T4_5.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2364
  | decide +kernel

theorem ok_root_3_5_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.l.v).add T5_4.r.v) T1_0.r T2_6.r T3_3.r T4_5.l T5_4.r suffix2364 = some suffix2364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.l.v).add T5_4.r.v) T1_0.r T2_6.r T3_3.r T4_5.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2364
  | decide +kernel

theorem ok_root_3_5_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.r.v).add T5_4.l.v) T1_0.r T2_6.r T3_3.r T4_5.r T5_4.l suffix2364 = some suffix2364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.r.v).add T5_4.l.v) T1_0.r T2_6.r T3_3.r T4_5.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2364
  | decide +kernel

theorem ok_root_3_5_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.r.v).add T5_4.r.v) T1_0.r T2_6.r T3_3.r T4_5.r T5_4.r suffix2364 = some suffix2365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.r.v).add T5_4.r.v) T1_0.r T2_6.r T3_3.r T4_5.r T5_4.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2365
  | decide +kernel

theorem ok_root_3_5_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_6.v).add T3_3.v).add T4_5.v).add T5_4.v) T1_0 T2_6 T3_3 T4_5 T5_4 suffix1959 = some suffix2365 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_6 T3_3 T4_5 T5_4 suffix1960 = some suffix2365
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1960)
            · exact ok_root_3_5_4_b0
            · exact ok_root_3_5_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
            · exact ok_root_3_5_4_b2
            · exact ok_root_3_5_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
            · exact ok_root_3_5_4_b4
            · exact ok_root_3_5_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
            · exact ok_root_3_5_4_b6
            · exact ok_root_3_5_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
            · exact ok_root_3_5_4_b8
            · exact ok_root_3_5_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
            · exact ok_root_3_5_4_b10
            · exact ok_root_3_5_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
            · exact ok_root_3_5_4_b12
            · exact ok_root_3_5_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
            · exact ok_root_3_5_4_b14
            · exact ok_root_3_5_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2339)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2336)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2151)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1999)
            · exact ok_root_3_5_4_b16
            · exact ok_root_3_5_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2180)
            · exact ok_root_3_5_4_b18
            · exact ok_root_3_5_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2337)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2336)
            · exact ok_root_3_5_4_b20
            · exact ok_root_3_5_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2337)
            · exact ok_root_3_5_4_b22
            · exact ok_root_3_5_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2364)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2353)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2340)
            · exact ok_root_3_5_4_b24
            · exact ok_root_3_5_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2354)
            · exact ok_root_3_5_4_b26
            · exact ok_root_3_5_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2364)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2364)
            · exact ok_root_3_5_4_b28
            · exact ok_root_3_5_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2364)
            · exact ok_root_3_5_4_b30
            · exact ok_root_3_5_4_b31

theorem ok_root_3_5_5 : run_root_3_5 T5_5 suffix2365 = some suffix2396 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_5 ([0, 0, 13, 13, 2633180822067377354, 2759123281858688322, 0, 1976336973035115770, 1859965177009533542, 2228380222367544706, 2670260751632699550, 2544249112014344198, 2859165645209801150, 2778532856119054342, 3371859121114985318, 0, 3290020273040549018, 3538509900645662862, 3574274814731440518, 3835387965671268358, 0, 3192081329486176262, 2714822291844706310, 2976014804359897094, 3372189945408032774, 3111157874297831430, 1, 3538423661107576838, 3002345205546356742, 3960405706786640374, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2396
  | decide +kernel

theorem ok_root_3_5_6 : run_root_3_5 T5_6 suffix2396 = some suffix2396 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2396
  | decide +kernel

theorem ok_root_3_5_7 : run_root_3_5 T5_7 suffix2396 = some suffix2396 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2396
  | decide +kernel

theorem ok_root_3_5_8 : run_root_3_5 T5_8 suffix2396 = some suffix2396 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2396
  | decide +kernel

theorem ok_root_3_5_9 : run_root_3_5 T5_9 suffix2396 = some suffix2396 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2396
  | decide +kernel

theorem ok_root_3_5_10 : run_root_3_5 T5_10 suffix2396 = some suffix2396 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2396
  | decide +kernel

theorem ok_root_3_5_11 : run_root_3_5 T5_11 suffix2396 = some suffix2396 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2396
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix1958 = some suffix2396 := by
  have h12 : allH [] run_root_3_5 suffix2396 = some suffix2396 := rfl
  have h11 := prepend (f := run_root_3_5) ok_root_3_5_11 h12
  have h10 := prepend (f := run_root_3_5) ok_root_3_5_10 h11
  have h9 := prepend (f := run_root_3_5) ok_root_3_5_9 h10
  have h8 := prepend (f := run_root_3_5) ok_root_3_5_8 h9
  have h7 := prepend (f := run_root_3_5) ok_root_3_5_7 h8
  have h6 := prepend (f := run_root_3_5) ok_root_3_5_6 h7
  have h5 := prepend (f := run_root_3_5) ok_root_3_5_5 h6
  have h4 := prepend (f := run_root_3_5) ok_root_3_5_4 h5
  have h3 := prepend (f := run_root_3_5) ok_root_3_5_3 h4
  have h2 := prepend (f := run_root_3_5) ok_root_3_5_2 h3
  have h1 := prepend (f := run_root_3_5) ok_root_3_5_1 h2
  have h0 := prepend (f := run_root_3_5) ok_root_3_5_0 h1
  exact h0

theorem ok_root_3_6 : run_root_3 T4_6 suffix2396 = some suffix2405 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_6 ([0, 2876457263061723018, 2985145937383461470, 3038691844418348458, 3272686002068004870, 0, 2660710070772707334, 2912230434361049094, 3110362291987513350] ++ tail) = some tail from by
      intro tail
      rfl) suffix2405
  | decide +kernel

theorem ok_root_3_7 : run_root_3 T4_7 suffix2405 = some suffix2405 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2405
  | decide +kernel

theorem ok_root_3_8 : run_root_3 T4_8 suffix2405 = some suffix2405 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2405
  | decide +kernel

theorem ok_root_3_9 : run_root_3 T4_9 suffix2405 = some suffix2405 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2405
  | decide +kernel

theorem ok_root_3_10 : run_root_3 T4_10 suffix2405 = some suffix2410 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_10 ([0, 9, 0, 2885846473887459602, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2410
  | decide +kernel

theorem ok_root_3_11 : run_root_3 T4_11 suffix2410 = some suffix2426 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_11 ([0, 9, 9, 9, 0, 3057185355118127786, 0, 9, 9, 9, 9, 9, 2615753976554220362, 2912823927977135182, 3192390616549956902, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2426
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix1948 = some suffix2426 := by
  have h12 : allH [] run_root_3 suffix2426 = some suffix2426 := rfl
  have h11 := prepend (f := run_root_3) ok_root_3_11 h12
  have h10 := prepend (f := run_root_3) ok_root_3_10 h11
  have h9 := prepend (f := run_root_3) ok_root_3_9 h10
  have h8 := prepend (f := run_root_3) ok_root_3_8 h9
  have h7 := prepend (f := run_root_3) ok_root_3_7 h8
  have h6 := prepend (f := run_root_3) ok_root_3_6 h7
  have h5 := prepend (f := run_root_3) ok_root_3_5 h6
  have h4 := prepend (f := run_root_3) ok_root_3_4 h5
  have h3 := prepend (f := run_root_3) ok_root_3_3 h4
  have h2 := prepend (f := run_root_3) ok_root_3_2 h3
  have h1 := prepend (f := run_root_3) ok_root_3_1 h2
  have h0 := prepend (f := run_root_3) ok_root_3_0 h1
  exact h0

noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_6.v).add T3_4.v).add v.v) T1_0 T2_6 T3_4 v L5

theorem ok_root_4_0 : run_root_4 T4_0 suffix2426 = some suffix2434 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_0 ([0, 0, 4609734704348994670, 3672925260681845138, 4608024149528626882, 4608328285401765146, 0, 3753383571394401650] ++ tail) = some tail from by
      intro tail
      rfl) suffix2434
  | decide +kernel

theorem ok_root_4_1 : run_root_4 T4_1 suffix2434 = some suffix2434 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2434
  | decide +kernel

theorem ok_root_4_2 : run_root_4 T4_2 suffix2434 = some suffix2434 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2434
  | decide +kernel

theorem ok_root_4_3 : run_root_4 T4_3 suffix2434 = some suffix2434 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2434
  | decide +kernel

theorem ok_root_4_4 : run_root_4 T4_4 suffix2434 = some suffix2434 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2434
  | decide +kernel

theorem ok_root_4_5 : run_root_4 T4_5 suffix2434 = some suffix2436 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_5 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2436
  | decide +kernel

theorem ok_root_4_6 : run_root_4 T4_6 suffix2436 = some suffix2438 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_6 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2438
  | decide +kernel

theorem ok_root_4_7 : run_root_4 T4_7 suffix2438 = some suffix2438 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2438
  | decide +kernel

theorem ok_root_4_8 : run_root_4 T4_8 suffix2438 = some suffix2438 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2438
  | decide +kernel

theorem ok_root_4_9 : run_root_4 T4_9 suffix2438 = some suffix2438 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2438
  | decide +kernel

theorem ok_root_4_10 : run_root_4 T4_10 suffix2438 = some suffix2464 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_10 ([0, 3475923372031362386, 3880592142664097798, 3011705431025846034, 0, 3926591575981048406, 3665040318247051270, 3492904687037128710, 1, 0, 9, 2381513993603705282, 3128962273044219090, 3484984932686864518, 9, 1777544916368319522, 0, 3209768411749801990, 1678237370550043134, 0, 1, 2514665803478712326, 0, 1, 1, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2464
  | decide +kernel

noncomputable def run_root_4_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_6.v).add T3_4.v).add T4_11.v).add v.v) T1_0 T2_6 T3_4 T4_11 v

theorem ok_root_4_11_0 : run_root_4_11 T5_0 suffix2464 = some suffix2465 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_0 ([3708839809270892354] ++ tail) = some tail from by
      intro tail
      rfl) suffix2465
  | decide +kernel

theorem ok_root_4_11_1 : run_root_4_11 T5_1 suffix2465 = some suffix2478 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_1 ([0, 3692157245759678266, 4610113056837058598, 0, 9, 3363210064245696594, 4025405544962132506, 9, 0, 4608529883750900594, 0, 4547055110415024134, 4609313668400906934] ++ tail) = some tail from by
      intro tail
      rfl) suffix2478
  | decide +kernel

theorem ok_root_4_11_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_4.l.v).add T4_11.l.v).add T5_2.l.v) T1_0.l T2_6.l T3_4.l T4_11.l T5_2.l suffix2479 = some suffix2486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_4.l.v).add T4_11.l.v).add T5_2.l.v) T1_0.l T2_6.l T3_4.l T4_11.l T5_2.l ([0, 3255589642779880178, 3512532393360513746, 4610917778396030386, 4610715795306992722, 21, 4610565695141877514] ++ tail) = some tail from by
      intro tail
      rfl) suffix2486
  | decide +kernel

theorem ok_root_4_11_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_4.l.v).add T4_11.l.v).add T5_2.r.v) T1_0.l T2_6.l T3_4.l T4_11.l T5_2.r suffix2486 = some suffix2487 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_4.l.v).add T4_11.l.v).add T5_2.r.v) T1_0.l T2_6.l T3_4.l T4_11.l T5_2.r ([4611130139458220694] ++ tail) = some tail from by
      intro tail
      rfl) suffix2487
  | decide +kernel

theorem ok_root_4_11_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_4.l.v).add T4_11.r.v).add T5_2.l.v) T1_0.l T2_6.l T3_4.l T4_11.r T5_2.l suffix2487 = some suffix2488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_4.l.v).add T4_11.r.v).add T5_2.l.v) T1_0.l T2_6.l T3_4.l T4_11.r T5_2.l ([4611005430230341970] ++ tail) = some tail from by
      intro tail
      rfl) suffix2488
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_06
