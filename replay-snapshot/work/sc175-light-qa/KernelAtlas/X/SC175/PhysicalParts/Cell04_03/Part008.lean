import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_03.Part007

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_1_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_11.r.v) T1_4.r T2_3.r T3_10.l T4_1.l T5_11.r suffix9755 = some suffix9768 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_11.r.v) T1_4.r T2_3.r T3_10.l T4_1.l T5_11.r ([0, 1637420076200098094, 1381383420842577918, 304673636977269522, 0, 845492126432627926, 2219576916042272302, 2886319895247064854, 9, 2300641846773869958, 2493306276365203346, 2886293897810021830, 3556550685324257554] ++ tail) = some tail from by
      intro tail
      rfl) suffix9768
  | decide +kernel

theorem ok_root_10_1_11_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.l suffix9769 = some suffix9802 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.l ([0, 839, 1131, 1131, 1131, 839, 839, 455, 455, 1131, 1131, 1131, 1131, 839, 839, 839, 1131, 627, 627, 627, 1131, 627, 627, 627, 627, 627, 1131, 1131, 1131, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix9802
  | decide +kernel

theorem ok_root_10_1_11_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.r suffix9802 = some suffix9832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.r ([0, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131] ++ tail) = some tail from by
      intro tail
      rfl) suffix9832
  | decide +kernel

theorem ok_root_10_1_11_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.l suffix9832 = some suffix9865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.l ([0, 455, 455, 455, 455, 455, 455, 455, 455, 1131, 1131, 1131, 1131, 455, 455, 455, 455, 1131, 1131, 1131, 1131, 455, 455, 455, 455, 1131, 1131, 1131, 1131, 1131, 1131, 455, 455] ++ tail) = some tail from by
      intro tail
      rfl) suffix9865
  | decide +kernel

theorem ok_root_10_1_11_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.r suffix9865 = some suffix9898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.r ([0, 1131, 1131, 455, 1131, 455, 455, 455, 455, 1131, 1131, 1131, 1131, 455, 1131, 455, 455, 1131, 1131, 1131, 1131, 455, 1131, 455, 455, 1131, 1131, 1131, 1131, 1131, 1131, 455, 1131] ++ tail) = some tail from by
      intro tail
      rfl) suffix9898
  | decide +kernel

theorem ok_root_10_1_11_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.l suffix9898 = some suffix9931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.l ([0, 839, 839, 455, 455, 839, 839, 455, 455, 839, 839, 839, 839, 839, 839, 839, 455, 627, 627, 627, 627, 627, 627, 627, 455, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix9931
  | decide +kernel

theorem ok_root_10_1_11_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.r suffix9931 = some suffix9964 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.r ([0, 839, 1131, 455, 1131, 839, 839, 455, 1131, 839, 1131, 839, 1131, 839, 839, 839, 1131, 627, 1131, 839, 1131, 839, 839, 839, 1131, 839, 1131, 839, 1131, 839, 839, 839, 839] ++ tail) = some tail from by
      intro tail
      rfl) suffix9964
  | decide +kernel

theorem ok_root_10_1_11_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.l suffix9964 = some suffix9997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.l ([0, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455] ++ tail) = some tail from by
      intro tail
      rfl) suffix9997
  | decide +kernel

theorem ok_root_10_1_11_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.r suffix9997 = some suffix10030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.r ([0, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 1131, 455, 455, 455, 455, 455, 455] ++ tail) = some tail from by
      intro tail
      rfl) suffix10030
  | decide +kernel

theorem ok_root_10_1_11_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.l suffix10030 = some suffix10047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.l ([0, 1131, 1131, 839, 839, 1131, 1131, 1131, 1131, 1131, 1131, 839, 839, 1131, 1131, 1131, 1131] ++ tail) = some tail from by
      intro tail
      rfl) suffix10047
  | decide +kernel

theorem ok_root_10_1_11_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.r suffix10047 = some suffix10055 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.r ([0, 1131, 1131, 1131, 1131, 1131, 1131, 1131] ++ tail) = some tail from by
      intro tail
      rfl) suffix10055
  | decide +kernel

theorem ok_root_10_1_11_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.l suffix10055 = some suffix10081 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.l ([0, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131] ++ tail) = some tail from by
      intro tail
      rfl) suffix10081
  | decide +kernel

theorem ok_root_10_1_11_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.r suffix10081 = some suffix10108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.r ([0, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131] ++ tail) = some tail from by
      intro tail
      rfl) suffix10108
  | decide +kernel

theorem ok_root_10_1_11_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.l suffix10108 = some suffix10137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.l ([0, 839, 839, 839, 839, 839, 839, 839, 839, 839, 1131, 839, 839, 627, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839] ++ tail) = some tail from by
      intro tail
      rfl) suffix10137
  | decide +kernel

theorem ok_root_10_1_11_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.r suffix10137 = some suffix10163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.r ([0, 839, 1131, 1131, 1131, 839, 839, 839, 1131, 1131, 839, 1131, 839, 1131, 839, 1131, 839, 839, 839, 839, 839, 1131, 1131, 839, 839, 1131] ++ tail) = some tail from by
      intro tail
      rfl) suffix10163
  | decide +kernel

theorem ok_root_10_1_11_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.l suffix10163 = some suffix10196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.l ([0, 1131, 1131, 455, 455, 839, 455, 455, 455, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 455, 839, 839, 455, 455, 1131, 1131, 1131, 1131, 839, 839, 1131, 1131] ++ tail) = some tail from by
      intro tail
      rfl) suffix10196
  | decide +kernel

theorem ok_root_10_1_11_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.r suffix10196 = some suffix10229 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.r ([0, 1131, 1131, 455, 455, 455, 1131, 455, 455, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 455, 1131, 839, 1131, 455, 455, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131] ++ tail) = some tail from by
      intro tail
      rfl) suffix10229
  | decide +kernel

theorem ok_root_10_1_11_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.l suffix10229 = some suffix10262 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.l ([0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix10262
  | decide +kernel

theorem ok_root_10_1_11_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.r suffix10262 = some suffix10295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.r ([0, 627, 1131, 627, 1131, 627, 1131, 627, 1131, 627, 1131, 1131, 1131, 627, 1131, 627, 1131, 627, 7075783297350122, 627, 1131, 627, 627, 627, 627, 627, 6829596086622418, 627, 1131, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix10295
  | decide +kernel

theorem ok_root_10_1_11_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.l suffix10295 = some suffix10328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.l ([0, 627, 627, 1131, 1131, 627, 627, 1131, 1131, 627, 1131, 1131, 1131, 627, 627, 1131, 1131, 627, 627, 1131, 1131, 627, 627, 627, 627, 627, 627, 1131, 1131, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix10328
  | decide +kernel

theorem ok_root_10_1_11_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.r suffix10328 = some suffix10361 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.r ([0, 1131, 1131, 1131, 1131, 627, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 627, 1131, 1131, 1131, 627, 1131, 1131, 1131, 627, 627, 627, 1131, 627, 1131, 1131, 1131, 627, 627, 627, 1131] ++ tail) = some tail from by
      intro tail
      rfl) suffix10361
  | decide +kernel

theorem ok_root_10_1_11_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.l suffix10361 = some suffix10394 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.l ([0, 627, 627, 627, 627, 467, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 467, 467, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix10394
  | decide +kernel

theorem ok_root_10_1_11_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.r suffix10394 = some suffix10427 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.r ([0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix10427
  | decide +kernel

theorem ok_root_10_1_11_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.l suffix10427 = some suffix10460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.l ([0, 627, 627, 455, 455, 627, 455, 455, 455, 627, 627, 627, 455, 627, 627, 455, 455, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix10460
  | decide +kernel

theorem ok_root_10_1_11_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.r suffix10460 = some suffix10493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.r ([0, 627, 1131, 455, 455, 455, 1131, 455, 455, 627, 1131, 455, 1131, 627, 627, 455, 455, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix10493
  | decide +kernel

theorem ok_root_10_1_11_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.l suffix10493 = some suffix10494 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.l ([744157920693842046] ++ tail) = some tail from by
      intro tail
      rfl) suffix10494
  | decide +kernel

theorem ok_root_10_1_11_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.r suffix10494 = some suffix10513 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.r ([0, 1131, 1131, 627, 1131, 627, 1131, 1131, 1131, 627, 627, 1131, 627, 627, 627, 627, 627, 627, 1131] ++ tail) = some tail from by
      intro tail
      rfl) suffix10513
  | decide +kernel

theorem ok_root_10_1_11_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.l suffix10513 = some suffix10514 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.l ([798636376889995270] ++ tail) = some tail from by
      intro tail
      rfl) suffix10514
  | decide +kernel

theorem ok_root_10_1_11_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.r suffix10514 = some suffix10542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.r ([0, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 627, 627, 627, 1131, 627, 1131, 1131, 1131] ++ tail) = some tail from by
      intro tail
      rfl) suffix10542
  | decide +kernel

theorem ok_root_10_1_11_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.l suffix10542 = some suffix10575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.l ([0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix10575
  | decide +kernel

theorem ok_root_10_1_11_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.r suffix10575 = some suffix10608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.r ([0, 627, 1131, 627, 1131, 627, 839, 627, 627, 839, 1131, 1131, 1131, 839, 839, 627, 839, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix10608
  | decide +kernel

theorem ok_root_10_1_11_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.l suffix10608 = some suffix10641 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.l ([0, 627, 627, 1131, 1131, 627, 627, 1131, 627, 1131, 1131, 1131, 1131, 839, 627, 1131, 1131, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix10641
  | decide +kernel

theorem ok_root_10_1_11_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.r suffix10641 = some suffix10674 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.r ([0, 627, 1131, 1131, 1131, 627, 1131, 455, 1131, 1131, 1131, 1131, 1131, 839, 1131, 1131, 1131, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 1131, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix10674
  | decide +kernel

theorem ok_root_10_1_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_11.l.v) T1_4.r T2_3.r T3_10.l T4_1.r T5_11.l suffix9768 = some suffix10674 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_3.r T3_10.l T4_1.r T5_11.l suffix9769 = some suffix10674
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10229)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10030)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9898)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9832)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9802)
            · exact ok_root_10_1_11_b26_b0
            · exact ok_root_10_1_11_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9865)
            · exact ok_root_10_1_11_b26_b2
            · exact ok_root_10_1_11_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9964)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9931)
            · exact ok_root_10_1_11_b26_b4
            · exact ok_root_10_1_11_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9997)
            · exact ok_root_10_1_11_b26_b6
            · exact ok_root_10_1_11_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10108)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10055)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10047)
            · exact ok_root_10_1_11_b26_b8
            · exact ok_root_10_1_11_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10081)
            · exact ok_root_10_1_11_b26_b10
            · exact ok_root_10_1_11_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10163)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10137)
            · exact ok_root_10_1_11_b26_b12
            · exact ok_root_10_1_11_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10196)
            · exact ok_root_10_1_11_b26_b14
            · exact ok_root_10_1_11_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10493)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10361)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10295)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10262)
            · exact ok_root_10_1_11_b26_b16
            · exact ok_root_10_1_11_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10328)
            · exact ok_root_10_1_11_b26_b18
            · exact ok_root_10_1_11_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10427)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10394)
            · exact ok_root_10_1_11_b26_b20
            · exact ok_root_10_1_11_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10460)
            · exact ok_root_10_1_11_b26_b22
            · exact ok_root_10_1_11_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10542)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10513)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10494)
            · exact ok_root_10_1_11_b26_b24
            · exact ok_root_10_1_11_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10514)
            · exact ok_root_10_1_11_b26_b26
            · exact ok_root_10_1_11_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10608)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10575)
            · exact ok_root_10_1_11_b26_b28
            · exact ok_root_10_1_11_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10641)
            · exact ok_root_10_1_11_b26_b30
            · exact ok_root_10_1_11_b26_b31

theorem ok_root_10_1_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_11.r.v) T1_4.r T2_3.r T3_10.l T4_1.r T5_11.r suffix10674 = some suffix10907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_11.r.v) T1_4.r T2_3.r T3_10.l T4_1.r T5_11.r ([0, 1120205253849905406, 319751855414253650, 0, 1131, 13, 1131, 1131, 404095528514284878, 1131, 1985433638574739198, 1850369724708015862, 1768243830949149062, 1131, 13, 1131, 0, 1131, 455, 455, 455, 1131, 455, 1131, 455, 1131, 455, 1131, 455, 1131, 1131, 1131, 1131, 1131, 1131, 455, 1131, 602907434552053758, 0, 1131, 0, 1131, 1131, 1131, 1131, 1131, 1131, 0, 1131, 1131, 1423, 1131, 1131, 0, 1131, 1131, 1131, 455, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 13, 1530473044890351298, 0, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 7682210768419722, 0, 710410594610097374, 1131, 746474541641297174, 2111534574169951798, 2021515409720258110, 2003421932272946742, 2034167503856334938, 1131, 557297003372571934, 1423, 1131, 2454009957773192950, 980683660957494398, 899654077806726278, 1025746011150421190, 2228637055063846294, 627, 2129531578061835694, 2327130396728227606, 627, 935674035782986902, 627, 2661096530413858286, 627, 2571086170647105022, 2030399283284643094, 0, 1131, 656424573686205734, 1131, 1131, 1131, 1904377976382484030, 455, 1823339622908481094, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 953723610074524886, 1131, 17, 2147686636750163390, 2075523592675249606, 1131, 2030531594046492126, 1131, 1131, 1131, 1131, 627, 2499090192209956374, 1131, 1131, 1760438418109771094, 0, 1131, 5, 1131, 1131, 0, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1287761862401717622, 0, 1423, 1131, 1131, 1423, 1131, 1423, 1131, 1131, 1423, 1131, 2106743998709233238, 1423, 627, 1423, 1131, 1423, 1131, 1423, 3102316043417463602, 0, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 627, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 2814419918984989410] ++ tail) = some tail from by
      intro tail
      rfl) suffix10907
  | decide +kernel

theorem ok_root_10_1_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_11.l.v) T1_4.r T2_3.r T3_10.r T4_1.l T5_11.l suffix10907 = some suffix11046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_11.l.v) T1_4.r T2_3.r T3_10.r T4_1.l T5_11.l ([0, 3945513919077907450, 0, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 467, 467, 467, 467, 467, 467, 467, 467, 839, 839, 839, 839, 839, 839, 839, 0, 839, 839, 839, 839, 839, 839, 839, 839, 839, 4294050310593292810, 13, 3684195190861383802, 3068156417392011802, 0, 467, 467, 467, 467, 467, 467, 839, 4027660656567122798, 0, 467, 467, 467, 467, 467, 467, 467, 467, 627, 839, 627, 627, 839, 839, 467, 839, 467, 467, 467, 467, 467, 467, 467, 467, 627, 627, 467, 627, 467, 839, 467, 467, 0, 839, 467, 839, 467, 467, 839, 839, 627, 839, 839, 839, 467, 4152112152750767838, 467, 627, 467, 467, 839, 627, 627, 627, 839, 627, 839, 4609443098912737682, 4609583931066284306, 4330941123889470034, 0, 839, 627, 627, 839, 839, 627, 627, 627, 627, 627, 627, 627, 627, 0, 839, 839, 839, 627, 627, 627, 839, 627, 4609064987947894594, 4339473334775580826] ++ tail) = some tail from by
      intro tail
      rfl) suffix11046
  | decide +kernel

theorem ok_root_10_1_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_11.r.v) T1_4.r T2_3.r T3_10.r T4_1.l T5_11.r suffix11046 = some suffix11049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_11.r.v) T1_4.r T2_3.r T3_10.r T4_1.l T5_11.r ([0, 3962336446460111950, 4069644384555608370] ++ tail) = some tail from by
      intro tail
      rfl) suffix11049
  | decide +kernel

theorem ok_root_10_1_11_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.r.l T4_1.r.l T5_11.l.l suffix11050 = some suffix11083 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.r.l T4_1.r.l T5_11.l.l ([0, 839, 839, 455, 455, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 467, 839, 839, 839, 467, 467, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839] ++ tail) = some tail from by
      intro tail
      rfl) suffix11083
  | decide +kernel

theorem ok_root_10_1_11_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.r.l T4_1.r.l T5_11.l.r suffix11083 = some suffix11113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.r.l T4_1.r.l T5_11.l.r ([0, 839, 839, 455, 3701145260673261078, 839, 839, 13, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839] ++ tail) = some tail from by
      intro tail
      rfl) suffix11113
  | decide +kernel

theorem ok_root_10_1_11_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.r.l T4_1.r.r T5_11.l.l suffix11113 = some suffix11146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.r.l T4_1.r.r T5_11.l.l ([0, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 839, 455, 455, 455] ++ tail) = some tail from by
      intro tail
      rfl) suffix11146
  | decide +kernel

theorem ok_root_10_1_11_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.r.l T4_1.r.r T5_11.l.r suffix11146 = some suffix11179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.r.l T4_1.r.r T5_11.l.r ([0, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455] ++ tail) = some tail from by
      intro tail
      rfl) suffix11179
  | decide +kernel

theorem ok_root_10_1_11_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.r.r T4_1.r.l T5_11.l.l suffix11179 = some suffix11180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.r.r T4_1.r.l T5_11.l.l ([4384359797769427362] ++ tail) = some tail from by
      intro tail
      rfl) suffix11180
  | decide +kernel

theorem ok_root_10_1_11_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.r.r T4_1.r.l T5_11.l.r suffix11180 = some suffix11181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.r.r T4_1.r.l T5_11.l.r ([4015522024600398458] ++ tail) = some tail from by
      intro tail
      rfl) suffix11181
  | decide +kernel

theorem ok_root_10_1_11_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.r.r T4_1.r.r T5_11.l.l suffix11181 = some suffix11182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.r.r T4_1.r.r T5_11.l.l ([4492718867818699066] ++ tail) = some tail from by
      intro tail
      rfl) suffix11182
  | decide +kernel

theorem ok_root_10_1_11_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.r.r T4_1.r.r T5_11.l.r suffix11182 = some suffix11183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.r.r T4_1.r.r T5_11.l.r ([4105761143024007738] ++ tail) = some tail from by
      intro tail
      rfl) suffix11183
  | decide +kernel

theorem ok_root_10_1_11_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.r.l T4_1.r.l T5_11.l.l suffix11183 = some suffix11209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.r.l T4_1.r.l T5_11.l.l ([0, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839] ++ tail) = some tail from by
      intro tail
      rfl) suffix11209
  | decide +kernel

theorem ok_root_10_1_11_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.r.l T4_1.r.l T5_11.l.r suffix11209 = some suffix11226 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.r.l T4_1.r.l T5_11.l.r ([0, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839] ++ tail) = some tail from by
      intro tail
      rfl) suffix11226
  | decide +kernel

theorem ok_root_10_1_11_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.r.l T4_1.r.r T5_11.l.l suffix11226 = some suffix11259 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.r.l T4_1.r.r T5_11.l.l ([0, 839, 455, 455, 455, 839, 839, 455, 455, 839, 839, 4076853923105252270, 1131, 839, 839, 4608634332382250282, 4608985926726514234, 839, 839, 455, 455, 839, 839, 4608968635129329122, 455, 839, 839, 1131, 1131, 839, 839, 4608696042413618378, 4609038840656459234] ++ tail) = some tail from by
      intro tail
      rfl) suffix11259
  | decide +kernel

theorem ok_root_10_1_11_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.r.l T4_1.r.r T5_11.l.r suffix11259 = some suffix11289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.r.l T4_1.r.r T5_11.l.r ([0, 455, 1131, 455, 455, 839, 455, 455, 1131, 1131, 455, 1131, 839, 13, 839, 839, 455, 455, 839, 839, 455, 455, 839, 1131, 1131, 1131, 839, 839, 1131, 1131] ++ tail) = some tail from by
      intro tail
      rfl) suffix11289
  | decide +kernel

theorem ok_root_10_1_11_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.r.r T4_1.r.l T5_11.l.l suffix11289 = some suffix11290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.r.r T4_1.r.l T5_11.l.l ([4419922402349271066] ++ tail) = some tail from by
      intro tail
      rfl) suffix11290
  | decide +kernel

theorem ok_root_10_1_11_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.r.r T4_1.r.l T5_11.l.r suffix11290 = some suffix11291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.r.r T4_1.r.l T5_11.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix11291
  | decide +kernel

theorem ok_root_10_1_11_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.r.r T4_1.r.r T5_11.l.l suffix11291 = some suffix11292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.r.r T4_1.r.r T5_11.l.l ([4510267073847179186] ++ tail) = some tail from by
      intro tail
      rfl) suffix11292
  | decide +kernel

theorem ok_root_10_1_11_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.r.r T4_1.r.r T5_11.l.r suffix11292 = some suffix11293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.r.r T4_1.r.r T5_11.l.r ([4114363722453002450] ++ tail) = some tail from by
      intro tail
      rfl) suffix11293
  | decide +kernel

theorem ok_root_10_1_11_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.r.l T4_1.r.l T5_11.l.l suffix11293 = some suffix11326 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.r.l T4_1.r.l T5_11.l.l ([0, 467, 467, 467, 627, 467, 467, 467, 467, 627, 627, 627, 627, 627, 627, 627, 627, 467, 467, 467, 467, 467, 467, 467, 467, 627, 627, 627, 627, 467, 467, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix11326
  | decide +kernel

theorem ok_root_10_1_11_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.r.l T4_1.r.l T5_11.l.r suffix11326 = some suffix11359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.r.l T4_1.r.l T5_11.l.r ([0, 627, 839, 627, 839, 467, 839, 839, 839, 627, 839, 627, 627, 839, 839, 627, 839, 467, 627, 627, 627, 467, 627, 467, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix11359
  | decide +kernel

theorem ok_root_10_1_11_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.r.l T4_1.r.r T5_11.l.l suffix11359 = some suffix11392 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.r.l T4_1.r.r T5_11.l.l ([0, 627, 455, 455, 455, 839, 839, 455, 455, 627, 627, 455, 455, 839, 627, 1343, 455, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix11392
  | decide +kernel

theorem ok_root_10_1_11_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.r.l T4_1.r.r T5_11.l.r suffix11392 = some suffix11425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.r.l T4_1.r.r T5_11.l.r ([0, 455, 4071020971765874294, 455, 455, 839, 4385639627877588046, 455, 455, 627, 839, 455, 455, 839, 839, 455, 455, 627, 627, 455, 627, 627, 627, 627, 4592998724690558038, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix11425
  | decide +kernel

theorem ok_root_10_1_11_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.r.r T4_1.r.l T5_11.l.l suffix11425 = some suffix11426 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.r.r T4_1.r.l T5_11.l.l ([4609803936588200082] ++ tail) = some tail from by
      intro tail
      rfl) suffix11426
  | decide +kernel

theorem ok_root_10_1_11_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.r.r T4_1.r.l T5_11.l.r suffix11426 = some suffix11427 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.r.r T4_1.r.l T5_11.l.r ([4430169849440467458] ++ tail) = some tail from by
      intro tail
      rfl) suffix11427
  | decide +kernel

theorem ok_root_10_1_11_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.r.r T4_1.r.r T5_11.l.l suffix11427 = some suffix11428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.r.r T4_1.r.r T5_11.l.l ([4610023942084966442] ++ tail) = some tail from by
      intro tail
      rfl) suffix11428
  | decide +kernel

theorem ok_root_10_1_11_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.r.r T4_1.r.r T5_11.l.r suffix11428 = some suffix11429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.r.r T4_1.r.r T5_11.l.r ([4556446561026324906] ++ tail) = some tail from by
      intro tail
      rfl) suffix11429
  | decide +kernel

theorem ok_root_10_1_11_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.r.l T4_1.r.l T5_11.l.l suffix11429 = some suffix11462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.r.l T4_1.r.l T5_11.l.l ([0, 627, 627, 627, 627, 839, 839, 839, 627, 839, 839, 839, 627, 839, 839, 839, 839, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix11462
  | decide +kernel

theorem ok_root_10_1_11_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.r.l T4_1.r.l T5_11.l.r suffix11462 = some suffix11494 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.r.l T4_1.r.l T5_11.l.r ([0, 627, 839, 627, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 839, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix11494
  | decide +kernel

theorem ok_root_10_1_11_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.r.l T4_1.r.r T5_11.l.l suffix11494 = some suffix11527 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.r.l T4_1.r.r T5_11.l.l ([0, 627, 627, 1131, 455, 839, 839, 839, 839, 839, 839, 1131, 1131, 839, 839, 4608748947770422370, 839, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 4608793057034212342, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix11527
  | decide +kernel

theorem ok_root_10_1_11_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.r.l T4_1.r.r T5_11.l.r suffix11527 = some suffix11560 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.r.l T4_1.r.r T5_11.l.r ([0, 627, 839, 455, 455, 839, 839, 455, 455, 839, 839, 1131, 1131, 839, 839, 839, 1131, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix11560
  | decide +kernel

theorem ok_root_10_1_11_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.r.r T4_1.r.l T5_11.l.l suffix11560 = some suffix11561 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.r.r T4_1.r.l T5_11.l.l ([4609293780914222810] ++ tail) = some tail from by
      intro tail
      rfl) suffix11561
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_03
