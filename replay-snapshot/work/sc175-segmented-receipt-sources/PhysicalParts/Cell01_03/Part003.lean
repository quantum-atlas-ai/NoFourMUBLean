import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_03.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_4_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_3.l T3_8.l T4_4.l T5_1.r suffix2930 = some suffix2931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_3.l T3_8.l T4_4.l T5_1.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2931
  | decide +kernel

theorem ok_root_8_4_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_3.l T3_8.l T4_4.r T5_1.l suffix2931 = some suffix2931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_3.l T3_8.l T4_4.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2931
  | decide +kernel

theorem ok_root_8_4_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_3.l T3_8.l T4_4.r T5_1.r suffix2931 = some suffix2931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_3.l T3_8.l T4_4.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2931
  | decide +kernel

theorem ok_root_8_4_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_3.l T3_8.r T4_4.l T5_1.l suffix2931 = some suffix2941 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_3.l T3_8.r T4_4.l T5_1.l ([0, 1481521556297295626, 2210524154512615010, 1715867212196541642, 2327758482120033490, 450356180895287850, 1553350452662331466, 774615585508194290, 1616594361173755538, 468370253381585298] ++ tail) = some tail from by
      intro tail
      rfl) suffix2941
  | decide +kernel

theorem ok_root_8_4_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_3.l T3_8.r T4_4.l T5_1.r suffix2941 = some suffix2942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_3.l T3_8.r T4_4.l T5_1.r ([2561488266022905794] ++ tail) = some tail from by
      intro tail
      rfl) suffix2942
  | decide +kernel

theorem ok_root_8_4_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_3.l T3_8.r T4_4.r T5_1.l suffix2942 = some suffix2943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_3.l T3_8.r T4_4.r T5_1.l ([2157219940597560970] ++ tail) = some tail from by
      intro tail
      rfl) suffix2943
  | decide +kernel

theorem ok_root_8_4_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_3.l T3_8.r T4_4.r T5_1.r suffix2943 = some suffix2944 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_3.l T3_8.r T4_4.r T5_1.r ([2624802543446140338] ++ tail) = some tail from by
      intro tail
      rfl) suffix2944
  | decide +kernel

theorem ok_root_8_4_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_3.r T3_8.l T4_4.l T5_1.l suffix2944 = some suffix2955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_3.r T3_8.l T4_4.l T5_1.l ([0, 2804928936380670670, 13, 3003289629957066926, 13, 3192115359283921110, 13, 3219119682463305734, 3228161748652302534, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2955
  | decide +kernel

theorem ok_root_8_4_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_3.r T3_8.l T4_4.l T5_1.r suffix2955 = some suffix2956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_3.r T3_8.l T4_4.l T5_1.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2956
  | decide +kernel

theorem ok_root_8_4_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_3.r T3_8.l T4_4.r T5_1.l suffix2956 = some suffix2957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_3.r T3_8.l T4_4.r T5_1.l ([3327381780707647494] ++ tail) = some tail from by
      intro tail
      rfl) suffix2957
  | decide +kernel

theorem ok_root_8_4_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_3.r T3_8.l T4_4.r T5_1.r suffix2957 = some suffix2957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_3.r T3_8.l T4_4.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2957
  | decide +kernel

theorem ok_root_8_4_1_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_4.l.l T5_1.l.l suffix2958 = some suffix2990 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_4.l.l T5_1.l.l ([0, 107, 107, 107, 107, 107, 107, 107, 107, 703, 719, 719, 107, 703, 107, 107, 107, 703, 719, 719, 703, 703, 719, 719, 703, 703, 719, 719, 703, 703, 719, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix2990
  | decide +kernel

theorem ok_root_8_4_1_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_4.l.l T5_1.l.r suffix2990 = some suffix2991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_4.l.l T5_1.l.r ([2570688979534202082] ++ tail) = some tail from by
      intro tail
      rfl) suffix2991
  | decide +kernel

theorem ok_root_8_4_1_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_4.l.r T5_1.l.l suffix2991 = some suffix2992 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_4.l.r T5_1.l.l ([2409254283409609166] ++ tail) = some tail from by
      intro tail
      rfl) suffix2992
  | decide +kernel

theorem ok_root_8_4_1_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_4.l.r T5_1.l.r suffix2992 = some suffix2993 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_4.l.r T5_1.l.r ([2687940899361211190] ++ tail) = some tail from by
      intro tail
      rfl) suffix2993
  | decide +kernel

theorem ok_root_8_4_1_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_4.l.l T5_1.l.l suffix2993 = some suffix3026 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_4.l.l T5_1.l.l ([0, 107, 107, 107, 107, 719, 107, 107, 107, 703, 107, 107, 107, 703, 719, 719, 107, 703, 703, 719, 719, 703, 719, 719, 719, 703, 703, 719, 719, 703, 703, 719, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix3026
  | decide +kernel

theorem ok_root_8_4_1_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_4.l.l T5_1.l.r suffix3026 = some suffix3058 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_4.l.l T5_1.l.r ([0, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 719, 107, 107, 719, 13, 107, 13, 719, 719, 13, 703, 719, 719, 719, 719, 719, 719, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix3058
  | decide +kernel

theorem ok_root_8_4_1_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_4.l.r T5_1.l.l suffix3058 = some suffix3087 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_4.l.r T5_1.l.l ([0, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 719, 107, 719, 107, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix3087
  | decide +kernel

theorem ok_root_8_4_1_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_4.l.r T5_1.l.r suffix3087 = some suffix3112 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_4.l.r T5_1.l.r ([0, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107] ++ tail) = some tail from by
      intro tail
      rfl) suffix3112
  | decide +kernel

theorem ok_root_8_4_1_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_4.l.l T5_1.l.l suffix3112 = some suffix3145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_4.l.l T5_1.l.l ([0, 703, 719, 719, 719, 703, 703, 719, 719, 719, 719, 719, 719, 703, 719, 719, 719, 703, 703, 719, 719, 703, 703, 719, 719, 703, 719, 719, 719, 703, 703, 719, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix3145
  | decide +kernel

theorem ok_root_8_4_1_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_4.l.l T5_1.l.r suffix3145 = some suffix3146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_4.l.l T5_1.l.r ([2930862600661418830] ++ tail) = some tail from by
      intro tail
      rfl) suffix3146
  | decide +kernel

theorem ok_root_8_4_1_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_4.l.r T5_1.l.l suffix3146 = some suffix3147 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_4.l.r T5_1.l.l ([2994247469651775494] ++ tail) = some tail from by
      intro tail
      rfl) suffix3147
  | decide +kernel

theorem ok_root_8_4_1_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_4.l.r T5_1.l.r suffix3147 = some suffix3148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_4.l.r T5_1.l.r ([3030108918101303686] ++ tail) = some tail from by
      intro tail
      rfl) suffix3148
  | decide +kernel

theorem ok_root_8_4_1_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_4.l.l T5_1.l.l suffix3148 = some suffix3181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_4.l.l T5_1.l.l ([0, 703, 703, 719, 107, 703, 703, 719, 719, 703, 703, 719, 719, 703, 719, 719, 719, 703, 703, 703, 719, 703, 703, 719, 719, 703, 703, 719, 719, 703, 703, 719, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix3181
  | decide +kernel

theorem ok_root_8_4_1_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_4.l.l T5_1.l.r suffix3181 = some suffix3214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_4.l.l T5_1.l.r ([0, 719, 719, 107, 107, 719, 719, 107, 107, 719, 719, 719, 719, 719, 719, 719, 719, 703, 719, 719, 719, 703, 719, 719, 719, 703, 719, 719, 719, 703, 719, 719, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix3214
  | decide +kernel

theorem ok_root_8_4_1_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_4.l.r T5_1.l.l suffix3214 = some suffix3247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_4.l.r T5_1.l.l ([0, 719, 107, 719, 107, 719, 107, 719, 107, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix3247
  | decide +kernel

theorem ok_root_8_4_1_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_4.l.r T5_1.l.r suffix3247 = some suffix3280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_4.l.r T5_1.l.r ([0, 107, 107, 107, 107, 107, 107, 107, 107, 719, 719, 719, 719, 719, 719, 719, 107, 719, 719, 719, 719, 719, 719, 719, 107, 719, 719, 719, 719, 719, 719, 719, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix3280
  | decide +kernel

theorem ok_root_8_4_1_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_4.l.l T5_1.l.l suffix3280 = some suffix3281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_4.l.l T5_1.l.l ([1985546483099551042] ++ tail) = some tail from by
      intro tail
      rfl) suffix3281
  | decide +kernel

theorem ok_root_8_4_1_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_4.l.l T5_1.l.r suffix3281 = some suffix3282 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_4.l.l T5_1.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3282
  | decide +kernel

theorem ok_root_8_4_1_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_4.l.r T5_1.l.l suffix3282 = some suffix3283 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_4.l.r T5_1.l.l ([2120830393580131214] ++ tail) = some tail from by
      intro tail
      rfl) suffix3283
  | decide +kernel

theorem ok_root_8_4_1_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_4.l.r T5_1.l.r suffix3283 = some suffix3284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_4.l.r T5_1.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3284
  | decide +kernel

theorem ok_root_8_4_1_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_8.r.r T4_4.l.l T5_1.l.l suffix3284 = some suffix3285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_8.r.r T4_4.l.l T5_1.l.l ([1044795538138728306] ++ tail) = some tail from by
      intro tail
      rfl) suffix3285
  | decide +kernel

theorem ok_root_8_4_1_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_8.r.r T4_4.l.l T5_1.l.r suffix3285 = some suffix3286 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_8.r.r T4_4.l.l T5_1.l.r ([1895386529940137674] ++ tail) = some tail from by
      intro tail
      rfl) suffix3286
  | decide +kernel

theorem ok_root_8_4_1_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_8.r.r T4_4.l.r T5_1.l.l suffix3286 = some suffix3287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.l T3_8.r.r T4_4.l.r T5_1.l.l ([1220471348077417930] ++ tail) = some tail from by
      intro tail
      rfl) suffix3287
  | decide +kernel

theorem ok_root_8_4_1_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_8.r.r T4_4.l.r T5_1.l.r suffix3287 = some suffix3288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.l T3_8.r.r T4_4.l.r T5_1.l.r ([1949570462772733298] ++ tail) = some tail from by
      intro tail
      rfl) suffix3288
  | decide +kernel

theorem ok_root_8_4_1_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_8.r.l T4_4.l.l T5_1.l.l suffix3288 = some suffix3289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_8.r.l T4_4.l.l T5_1.l.l ([2480757724374934374] ++ tail) = some tail from by
      intro tail
      rfl) suffix3289
  | decide +kernel

theorem ok_root_8_4_1_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_8.r.l T4_4.l.l T5_1.l.r suffix3289 = some suffix3290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_8.r.l T4_4.l.l T5_1.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3290
  | decide +kernel

theorem ok_root_8_4_1_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_8.r.l T4_4.l.r T5_1.l.l suffix3290 = some suffix3291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_8.r.l T4_4.l.r T5_1.l.l ([2625048834168942998] ++ tail) = some tail from by
      intro tail
      rfl) suffix3291
  | decide +kernel

theorem ok_root_8_4_1_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_8.r.l T4_4.l.r T5_1.l.r suffix3291 = some suffix3292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_8.r.l T4_4.l.r T5_1.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3292
  | decide +kernel

theorem ok_root_8_4_1_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_8.r.r T4_4.l.l T5_1.l.l suffix3292 = some suffix3293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_8.r.r T4_4.l.l T5_1.l.l ([1841572032646169882] ++ tail) = some tail from by
      intro tail
      rfl) suffix3293
  | decide +kernel

theorem ok_root_8_4_1_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_8.r.r T4_4.l.l T5_1.l.r suffix3293 = some suffix3294 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_8.r.r T4_4.l.l T5_1.l.r ([2309568162190107994] ++ tail) = some tail from by
      intro tail
      rfl) suffix3294
  | decide +kernel

theorem ok_root_8_4_1_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_8.r.r T4_4.l.r T5_1.l.l suffix3294 = some suffix3295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_3.r.r T3_8.r.r T4_4.l.r T5_1.l.l ([1931925499868812022] ++ tail) = some tail from by
      intro tail
      rfl) suffix3295
  | decide +kernel

theorem ok_root_8_4_1_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_8.r.r T4_4.l.r T5_1.l.r suffix3295 = some suffix3296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_3.r.r T3_8.r.r T4_4.l.r T5_1.l.r ([2381766493578314718] ++ tail) = some tail from by
      intro tail
      rfl) suffix3296
  | decide +kernel

theorem ok_root_8_4_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_3.r T3_8.r T4_4.l T5_1.l suffix2957 = some suffix3296 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_3.r T3_8.r T4_4.l T5_1.l suffix2958 = some suffix3296
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3280)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3112)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2993)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2991)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2990)
            · exact ok_root_8_4_1_b12_b0
            · exact ok_root_8_4_1_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2992)
            · exact ok_root_8_4_1_b12_b2
            · exact ok_root_8_4_1_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3058)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3026)
            · exact ok_root_8_4_1_b12_b4
            · exact ok_root_8_4_1_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3087)
            · exact ok_root_8_4_1_b12_b6
            · exact ok_root_8_4_1_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3148)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3146)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3145)
            · exact ok_root_8_4_1_b12_b8
            · exact ok_root_8_4_1_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3147)
            · exact ok_root_8_4_1_b12_b10
            · exact ok_root_8_4_1_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3214)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3181)
            · exact ok_root_8_4_1_b12_b12
            · exact ok_root_8_4_1_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3247)
            · exact ok_root_8_4_1_b12_b14
            · exact ok_root_8_4_1_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3288)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3284)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3282)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3281)
            · exact ok_root_8_4_1_b12_b16
            · exact ok_root_8_4_1_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3283)
            · exact ok_root_8_4_1_b12_b18
            · exact ok_root_8_4_1_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3286)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3285)
            · exact ok_root_8_4_1_b12_b20
            · exact ok_root_8_4_1_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3287)
            · exact ok_root_8_4_1_b12_b22
            · exact ok_root_8_4_1_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3292)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3290)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3289)
            · exact ok_root_8_4_1_b12_b24
            · exact ok_root_8_4_1_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3291)
            · exact ok_root_8_4_1_b12_b26
            · exact ok_root_8_4_1_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3294)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3293)
            · exact ok_root_8_4_1_b12_b28
            · exact ok_root_8_4_1_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3295)
            · exact ok_root_8_4_1_b12_b30
            · exact ok_root_8_4_1_b12_b31

theorem ok_root_8_4_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_3.r T3_8.r T4_4.l T5_1.r suffix3296 = some suffix3311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_3.r T3_8.r T4_4.l T5_1.r ([0, 13, 13, 2417584184611423890, 2444737723603584306, 13, 13, 2723705814071010642, 13, 2759892940613764054, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3311
  | decide +kernel

theorem ok_root_8_4_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_3.r T3_8.r T4_4.r T5_1.l suffix3311 = some suffix3321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_3.r T3_8.r T4_4.r T5_1.l ([0, 1670831997011579702, 2238179070530646686, 2994054496418852870, 3138283407343095814, 2454203142841806854, 2778408715952435294, 2832223788143464454, 2112184065698902286, 2490028806336602670] ++ tail) = some tail from by
      intro tail
      rfl) suffix3321
  | decide +kernel

theorem ok_root_8_4_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_3.r T3_8.r T4_4.r T5_1.r suffix3321 = some suffix3322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_3.r T3_8.r T4_4.r T5_1.r ([2877215229235151390] ++ tail) = some tail from by
      intro tail
      rfl) suffix3322
  | decide +kernel

theorem ok_root_8_4_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_3.l T3_8.l T4_4.l T5_1.l suffix3322 = some suffix3322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_3.l T3_8.l T4_4.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3322
  | decide +kernel

theorem ok_root_8_4_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_3.l T3_8.l T4_4.l T5_1.r suffix3322 = some suffix3322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_3.l T3_8.l T4_4.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3322
  | decide +kernel

theorem ok_root_8_4_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_3.l T3_8.l T4_4.r T5_1.l suffix3322 = some suffix3322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_3.l T3_8.l T4_4.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3322
  | decide +kernel

theorem ok_root_8_4_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_3.l T3_8.l T4_4.r T5_1.r suffix3322 = some suffix3322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_3.l T3_8.l T4_4.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3322
  | decide +kernel

theorem ok_root_8_4_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_3.l T3_8.r T4_4.l T5_1.l suffix3322 = some suffix3322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_3.l T3_8.r T4_4.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3322
  | decide +kernel

theorem ok_root_8_4_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_3.l T3_8.r T4_4.l T5_1.r suffix3322 = some suffix3322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_3.l T3_8.r T4_4.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3322
  | decide +kernel

theorem ok_root_8_4_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_3.l T3_8.r T4_4.r T5_1.l suffix3322 = some suffix3322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_3.l T3_8.r T4_4.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3322
  | decide +kernel

theorem ok_root_8_4_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_3.l T3_8.r T4_4.r T5_1.r suffix3322 = some suffix3322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_3.l T3_8.r T4_4.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3322
  | decide +kernel

theorem ok_root_8_4_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_3.r T3_8.l T4_4.l T5_1.l suffix3322 = some suffix3323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_3.r T3_8.l T4_4.l T5_1.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3323
  | decide +kernel

theorem ok_root_8_4_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_3.r T3_8.l T4_4.l T5_1.r suffix3323 = some suffix3323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_3.r T3_8.l T4_4.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3323
  | decide +kernel

theorem ok_root_8_4_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_3.r T3_8.l T4_4.r T5_1.l suffix3323 = some suffix3323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_3.r T3_8.l T4_4.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3323
  | decide +kernel

theorem ok_root_8_4_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_3.r T3_8.l T4_4.r T5_1.r suffix3323 = some suffix3323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_3.r T3_8.l T4_4.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3323
  | decide +kernel

theorem ok_root_8_4_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_3.r T3_8.r T4_4.l T5_1.l suffix3323 = some suffix3324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_3.r T3_8.r T4_4.l T5_1.l ([2084326607965275578] ++ tail) = some tail from by
      intro tail
      rfl) suffix3324
  | decide +kernel

theorem ok_root_8_4_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_3.r T3_8.r T4_4.l T5_1.r suffix3324 = some suffix3325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_3.r T3_8.r T4_4.l T5_1.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3325
  | decide +kernel

theorem ok_root_8_4_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_3.r T3_8.r T4_4.r T5_1.l suffix3325 = some suffix3325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_3.r T3_8.r T4_4.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3325
  | decide +kernel

theorem ok_root_8_4_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_3.r T3_8.r T4_4.r T5_1.r suffix3325 = some suffix3325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_3.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_3.r T3_8.r T4_4.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3325
  | decide +kernel

theorem ok_root_8_4_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_3.v).add T3_8.v).add T4_4.v).add T5_1.v) T1_1 T2_3 T3_8 T4_4 T5_1 suffix2926 = some suffix3325 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_3 T3_8 T4_4 T5_1 suffix2927 = some suffix3325
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3322)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2944)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2931)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2931)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2930)
            · exact ok_root_8_4_1_b0
            · exact ok_root_8_4_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2931)
            · exact ok_root_8_4_1_b2
            · exact ok_root_8_4_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2942)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2941)
            · exact ok_root_8_4_1_b4
            · exact ok_root_8_4_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2943)
            · exact ok_root_8_4_1_b6
            · exact ok_root_8_4_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2957)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2956)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2955)
            · exact ok_root_8_4_1_b8
            · exact ok_root_8_4_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2957)
            · exact ok_root_8_4_1_b10
            · exact ok_root_8_4_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3296)
            · exact ok_root_8_4_1_b12
            · exact ok_root_8_4_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3321)
            · exact ok_root_8_4_1_b14
            · exact ok_root_8_4_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3322)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3322)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3322)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3322)
            · exact ok_root_8_4_1_b16
            · exact ok_root_8_4_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3322)
            · exact ok_root_8_4_1_b18
            · exact ok_root_8_4_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3322)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3322)
            · exact ok_root_8_4_1_b20
            · exact ok_root_8_4_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3322)
            · exact ok_root_8_4_1_b22
            · exact ok_root_8_4_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3323)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3323)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3323)
            · exact ok_root_8_4_1_b24
            · exact ok_root_8_4_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3323)
            · exact ok_root_8_4_1_b26
            · exact ok_root_8_4_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3324)
            · exact ok_root_8_4_1_b28
            · exact ok_root_8_4_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3325)
            · exact ok_root_8_4_1_b30
            · exact ok_root_8_4_1_b31

theorem ok_root_8_4_2 : run_root_8_4 T5_2 suffix3325 = some suffix3328 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_2 ([0, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3328
  | decide +kernel

theorem ok_root_8_4_3 : run_root_8_4 T5_3 suffix3328 = some suffix3329 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_3 ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3329
  | decide +kernel

theorem ok_root_8_4_4 : run_root_8_4 T5_4 suffix3329 = some suffix3330 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_4 ([3474553508120692954] ++ tail) = some tail from by
      intro tail
      rfl) suffix3330
  | decide +kernel

theorem ok_root_8_4_5 : run_root_8_4 T5_5 suffix3330 = some suffix3331 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_5 ([3906037056185238230] ++ tail) = some tail from by
      intro tail
      rfl) suffix3331
  | decide +kernel

theorem ok_root_8_4_6 : run_root_8_4 T5_6 suffix3331 = some suffix3331 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3331
  | decide +kernel

theorem ok_root_8_4_7 : run_root_8_4 T5_7 suffix3331 = some suffix3331 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3331
  | decide +kernel

theorem ok_root_8_4_8 : run_root_8_4 T5_8 suffix3331 = some suffix3331 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3331
  | decide +kernel

theorem ok_root_8_4_9 : run_root_8_4 T5_9 suffix3331 = some suffix3331 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3331
  | decide +kernel

theorem ok_root_8_4_10 : run_root_8_4 T5_10 suffix3331 = some suffix3331 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3331
  | decide +kernel

theorem ok_root_8_4_11 : run_root_8_4 T5_11 suffix3331 = some suffix3332 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_11 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3332
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix2718 = some suffix3332 := by
  have h12 : allH [] run_root_8_4 suffix3332 = some suffix3332 := rfl
  have h11 := prepend (f := run_root_8_4) ok_root_8_4_11 h12
  have h10 := prepend (f := run_root_8_4) ok_root_8_4_10 h11
  have h9 := prepend (f := run_root_8_4) ok_root_8_4_9 h10
  have h8 := prepend (f := run_root_8_4) ok_root_8_4_8 h9
  have h7 := prepend (f := run_root_8_4) ok_root_8_4_7 h8
  have h6 := prepend (f := run_root_8_4) ok_root_8_4_6 h7
  have h5 := prepend (f := run_root_8_4) ok_root_8_4_5 h6
  have h4 := prepend (f := run_root_8_4) ok_root_8_4_4 h5
  have h3 := prepend (f := run_root_8_4) ok_root_8_4_3 h4
  have h2 := prepend (f := run_root_8_4) ok_root_8_4_2 h3
  have h1 := prepend (f := run_root_8_4) ok_root_8_4_1 h2
  have h0 := prepend (f := run_root_8_4) ok_root_8_4_0 h1
  exact h0

theorem ok_root_8_5 : run_root_8 T4_5 suffix3332 = some suffix3334 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3334
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix3334 = some suffix3334 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3334
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix3334 = some suffix3334 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3334
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix3334 = some suffix3334 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3334
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix3334 = some suffix3334 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3334
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix3334 = some suffix3334 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3334
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix3334 = some suffix3334 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3334
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix128 = some suffix3334 := by
  have h12 : allH [] run_root_8 suffix3334 = some suffix3334 := rfl
  have h11 := prepend (f := run_root_8) ok_root_8_11 h12
  have h10 := prepend (f := run_root_8) ok_root_8_10 h11
  have h9 := prepend (f := run_root_8) ok_root_8_9 h10
  have h8 := prepend (f := run_root_8) ok_root_8_8 h9
  have h7 := prepend (f := run_root_8) ok_root_8_7 h8
  have h6 := prepend (f := run_root_8) ok_root_8_6 h7
  have h5 := prepend (f := run_root_8) ok_root_8_5 h6
  have h4 := prepend (f := run_root_8) ok_root_8_4 h5
  have h3 := prepend (f := run_root_8) ok_root_8_3 h4
  have h2 := prepend (f := run_root_8) ok_root_8_2 h3
  have h1 := prepend (f := run_root_8) ok_root_8_1 h2
  have h0 := prepend (f := run_root_8) ok_root_8_0 h1
  exact h0

noncomputable def run_root_9 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_3.v).add T3_9.v).add v.v) T1_1 T2_3 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix3334 = some suffix3334 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3334
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix3334 = some suffix3334 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3334
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix3334 = some suffix3336 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3336
  | decide +kernel

noncomputable def run_root_9_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_3.v).add T3_9.v).add T4_3.v).add v.v) T1_1 T2_3 T3_9 T4_3 v

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_03
