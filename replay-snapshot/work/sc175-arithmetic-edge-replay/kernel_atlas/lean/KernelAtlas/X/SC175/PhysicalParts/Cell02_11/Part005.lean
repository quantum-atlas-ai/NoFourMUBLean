import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_11.Part004

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_5_1_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.l T2_11.l.l T3_4.l.r T4_5.r.r T5_1.l.r suffix6874 = some suffix6874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.l T2_11.l.l T3_4.l.r T4_5.r.r T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6874
  | decide +kernel

theorem ok_root_4_5_1_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.r.l T5_1.l.l suffix6874 = some suffix6893 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.r.l T5_1.l.l ([0, 607, 607, 607, 607, 379, 379, 379, 607, 607, 379, 379, 607, 379, 17, 607, 607, 379, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix6893
  | decide +kernel

theorem ok_root_4_5_1_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.r.l T5_1.l.r suffix6893 = some suffix6894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.r.l T5_1.l.r ([3134511940946201774] ++ tail) = some tail from by
      intro tail
      rfl) suffix6894
  | decide +kernel

theorem ok_root_4_5_1_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.r.r T5_1.l.l suffix6894 = some suffix6907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.r.r T5_1.l.l ([0, 607, 607, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix6907
  | decide +kernel

theorem ok_root_4_5_1_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.r.r T5_1.l.r suffix6907 = some suffix6908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.r.r T5_1.l.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix6908
  | decide +kernel

theorem ok_root_4_5_1_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.r.l T5_1.l.l suffix6908 = some suffix6925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.r.l T5_1.l.l ([0, 607, 607, 607, 607, 379, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix6925
  | decide +kernel

theorem ok_root_4_5_1_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.r.l T5_1.l.r suffix6925 = some suffix6926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.r.l T5_1.l.r ([4400023847618116878] ++ tail) = some tail from by
      intro tail
      rfl) suffix6926
  | decide +kernel

theorem ok_root_4_5_1_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.r.r T5_1.l.l suffix6926 = some suffix6947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.r.r T5_1.l.l ([0, 607, 607, 17, 607, 379, 379, 379, 379, 607, 607, 379, 4238159368056478002, 379, 379, 379, 379, 607, 607, 607, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix6947
  | decide +kernel

theorem ok_root_4_5_1_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.r.r T5_1.l.r suffix6947 = some suffix6948 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.r.r T5_1.l.r ([4607484402809911666] ++ tail) = some tail from by
      intro tail
      rfl) suffix6948
  | decide +kernel

theorem ok_root_4_5_1_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.r.l T5_1.l.l suffix6948 = some suffix6949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.r.l T5_1.l.l ([3206569809945558158] ++ tail) = some tail from by
      intro tail
      rfl) suffix6949
  | decide +kernel

theorem ok_root_4_5_1_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.r.l T5_1.l.r suffix6949 = some suffix6950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.r.l T5_1.l.r ([3499304051924171846] ++ tail) = some tail from by
      intro tail
      rfl) suffix6950
  | decide +kernel

theorem ok_root_4_5_1_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.r.r T5_1.l.l suffix6950 = some suffix6951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.r.r T5_1.l.l ([2954368376783326154] ++ tail) = some tail from by
      intro tail
      rfl) suffix6951
  | decide +kernel

theorem ok_root_4_5_1_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.r.r T5_1.l.r suffix6951 = some suffix6952 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.r.r T5_1.l.r ([3251606132506753978] ++ tail) = some tail from by
      intro tail
      rfl) suffix6952
  | decide +kernel

theorem ok_root_4_5_1_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.r.l T5_1.l.l suffix6952 = some suffix6983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.r.l T5_1.l.l ([0, 607, 3779161212701383226, 379, 379, 607, 1439, 379, 607, 379, 379, 607, 607, 379, 607, 291, 3761269976615361026, 291, 379, 4086431074933020538, 4023363070834251674, 291, 4023266391162361730, 379, 379, 291, 379, 419, 419, 291, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix6983
  | decide +kernel

theorem ok_root_4_5_1_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.r.l T5_1.l.r suffix6983 = some suffix6984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.r.l T5_1.l.r ([4112691360140630538] ++ tail) = some tail from by
      intro tail
      rfl) suffix6984
  | decide +kernel

theorem ok_root_4_5_1_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.r.r T5_1.l.l suffix6984 = some suffix7011 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.r.r T5_1.l.l ([0, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 291, 379, 379, 291, 379, 379, 291, 379, 379, 379, 291, 379, 379, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix7011
  | decide +kernel

theorem ok_root_4_5_1_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.r.r T5_1.l.r suffix7011 = some suffix7012 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.r.r T5_1.l.r ([4211208035940440450] ++ tail) = some tail from by
      intro tail
      rfl) suffix7012
  | decide +kernel

theorem ok_root_4_5_1_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.r.l T5_1.l.l suffix7012 = some suffix7045 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.r.l T5_1.l.l ([0, 379, 379, 379, 379, 379, 379, 379, 379, 379, 607, 379, 379, 379, 607, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix7045
  | decide +kernel

theorem ok_root_4_5_1_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.r.l T5_1.l.r suffix7045 = some suffix7046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.r.l T5_1.l.r ([3197562490398260446] ++ tail) = some tail from by
      intro tail
      rfl) suffix7046
  | decide +kernel

theorem ok_root_4_5_1_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.r.r T5_1.l.l suffix7046 = some suffix7078 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.r.r T5_1.l.l ([0, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix7078
  | decide +kernel

theorem ok_root_4_5_1_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.r.r T5_1.l.r suffix7078 = some suffix7079 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.r.r T5_1.l.r ([2972382655004388398] ++ tail) = some tail from by
      intro tail
      rfl) suffix7079
  | decide +kernel

theorem ok_root_4_5_1_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.r.l T5_1.l.l suffix7079 = some suffix7112 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.r.l T5_1.l.l ([0, 379, 607, 379, 379, 607, 607, 379, 379, 607, 607, 379, 379, 419, 607, 379, 607, 379, 379, 379, 379, 419, 419, 379, 379, 379, 379, 379, 379, 419, 419, 379, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix7112
  | decide +kernel

theorem ok_root_4_5_1_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.r.l T5_1.l.r suffix7112 = some suffix7131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.r.l T5_1.l.r ([0, 3823721966909528922, 379, 4203137577173129242, 607, 607, 607, 607, 3787877939291364098, 379, 419, 379, 419, 3832773095098161994, 379, 3805584440378268522, 419, 379, 4275371101510440898] ++ tail) = some tail from by
      intro tail
      rfl) suffix7131
  | decide +kernel

theorem ok_root_4_5_1_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.r.r T5_1.l.l suffix7131 = some suffix7164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.r.r T5_1.l.l ([0, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix7164
  | decide +kernel

theorem ok_root_4_5_1_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.r.r T5_1.l.r suffix7164 = some suffix7184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.r.r T5_1.l.r ([0, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix7184
  | decide +kernel

theorem ok_root_4_5_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_1.l.v) T1_2.l T2_11.l T3_4.l T4_5.r T5_1.l suffix6858 = some suffix7184 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.l T2_11.l T3_4.l T4_5.r T5_1.l suffix6859 = some suffix7184
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6948)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6874)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6861)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6860)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6860)
            · exact ok_root_4_5_1_b2_b0
            · exact ok_root_4_5_1_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6861)
            · exact ok_root_4_5_1_b2_b2
            · exact ok_root_4_5_1_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6868)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6868)
            · exact ok_root_4_5_1_b2_b4
            · exact ok_root_4_5_1_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6874)
            · exact ok_root_4_5_1_b2_b6
            · exact ok_root_4_5_1_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6908)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6894)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6893)
            · exact ok_root_4_5_1_b2_b8
            · exact ok_root_4_5_1_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6907)
            · exact ok_root_4_5_1_b2_b10
            · exact ok_root_4_5_1_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6926)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6925)
            · exact ok_root_4_5_1_b2_b12
            · exact ok_root_4_5_1_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6947)
            · exact ok_root_4_5_1_b2_b14
            · exact ok_root_4_5_1_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7012)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6952)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6950)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6949)
            · exact ok_root_4_5_1_b2_b16
            · exact ok_root_4_5_1_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6951)
            · exact ok_root_4_5_1_b2_b18
            · exact ok_root_4_5_1_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6984)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6983)
            · exact ok_root_4_5_1_b2_b20
            · exact ok_root_4_5_1_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7011)
            · exact ok_root_4_5_1_b2_b22
            · exact ok_root_4_5_1_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7079)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7046)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7045)
            · exact ok_root_4_5_1_b2_b24
            · exact ok_root_4_5_1_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7078)
            · exact ok_root_4_5_1_b2_b26
            · exact ok_root_4_5_1_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7131)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7112)
            · exact ok_root_4_5_1_b2_b28
            · exact ok_root_4_5_1_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7164)
            · exact ok_root_4_5_1_b2_b30
            · exact ok_root_4_5_1_b2_b31

theorem ok_root_4_5_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_1.r.v) T1_2.l T2_11.l T3_4.l T4_5.r T5_1.r suffix7184 = some suffix7185 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_1.r.v) T1_2.l T2_11.l T3_4.l T4_5.r T5_1.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7185
  | decide +kernel

theorem ok_root_4_5_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_1.l.v) T1_2.l T2_11.l T3_4.r T4_5.l T5_1.l suffix7185 = some suffix7200 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_1.l.v) T1_2.l T2_11.l T3_4.r T4_5.l T5_1.l ([0, 4610422362239055402, 4476099982571669778, 0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 4439426227493320554] ++ tail) = some tail from by
      intro tail
      rfl) suffix7200
  | decide +kernel

theorem ok_root_4_5_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_1.r.v) T1_2.l T2_11.l T3_4.r T4_5.l T5_1.r suffix7200 = some suffix7200 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_1.r.v) T1_2.l T2_11.l T3_4.r T4_5.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7200
  | decide +kernel

theorem ok_root_4_5_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_1.l.v) T1_2.l T2_11.l T3_4.r T4_5.r T5_1.l suffix7200 = some suffix7330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_1.l.v) T1_2.l T2_11.l T3_4.r T4_5.r T5_1.l ([0, 4609903633227535650, 4609596418562523718, 0, 607, 607, 607, 607, 0, 607, 4607963214694524314, 607, 607, 607, 4607910454896863018, 0, 607, 607, 4610265316843344726, 1439, 21, 419, 4610203675455960006, 607, 4610168628539634494, 3917822966453551470, 3881838244389068982, 4609921925626582370, 0, 1439, 607, 4600976771536524078, 1439, 1439, 1439, 1439, 1439, 379, 379, 379, 379, 1439, 4187863580580704390, 1439, 4609790456669500238, 3737634721721196934, 3503324589287563270, 0, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 419, 419, 607, 607, 419, 419, 607, 607, 419, 419, 419, 419, 419, 419, 607, 607, 0, 607, 419, 4610221319089451886, 419, 607, 607, 0, 607, 607, 379, 379, 607, 3791625471403729222, 1439, 607, 607, 379, 379, 607, 607, 607, 607, 379, 379, 379, 379, 607, 607, 607, 3773716772039467062, 379, 379, 379, 379, 607, 607, 607, 379, 0, 607, 4610485313121948102, 379, 379, 379, 4610353303250072286, 379, 379, 607, 3656552658364915990, 3282805716664238838, 3165765255098310894, 3399618489128829542] ++ tail) = some tail from by
      intro tail
      rfl) suffix7330
  | decide +kernel

theorem ok_root_4_5_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_1.r.v) T1_2.l T2_11.l T3_4.r T4_5.r T5_1.r suffix7330 = some suffix7331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_1.r.v) T1_2.l T2_11.l T3_4.r T4_5.r T5_1.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7331
  | decide +kernel

theorem ok_root_4_5_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_1.l.v) T1_2.l T2_11.r T3_4.l T4_5.l T5_1.l suffix7331 = some suffix7366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_1.l.v) T1_2.l T2_11.r T3_4.l T4_5.l T5_1.l ([0, 2783229722968608694, 3298112677206929222, 2846798795156844542, 0, 607, 607, 607, 607, 419, 419, 419, 419, 0, 1075, 3262919508940754542, 0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 4437445450010279934, 2074215497845271894] ++ tail) = some tail from by
      intro tail
      rfl) suffix7366
  | decide +kernel

theorem ok_root_4_5_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_1.r.v) T1_2.l T2_11.r T3_4.l T4_5.l T5_1.r suffix7366 = some suffix7367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_1.r.v) T1_2.l T2_11.r T3_4.l T4_5.l T5_1.r ([4032219098620305406] ++ tail) = some tail from by
      intro tail
      rfl) suffix7367
  | decide +kernel

theorem ok_root_4_5_1_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.l T2_11.r.l T3_4.l.l T4_5.r.l T5_1.l.l suffix7368 = some suffix7369 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.l T2_11.r.l T3_4.l.l T4_5.r.l T5_1.l.l ([2531028697760984670] ++ tail) = some tail from by
      intro tail
      rfl) suffix7369
  | decide +kernel

theorem ok_root_4_5_1_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.l T2_11.r.l T3_4.l.l T4_5.r.l T5_1.l.r suffix7369 = some suffix7370 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.l T2_11.r.l T3_4.l.l T4_5.r.l T5_1.l.r ([2882309949522144646] ++ tail) = some tail from by
      intro tail
      rfl) suffix7370
  | decide +kernel

theorem ok_root_4_5_1_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.l T2_11.r.l T3_4.l.l T4_5.r.r T5_1.l.l suffix7370 = some suffix7371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.l T2_11.r.l T3_4.l.l T4_5.r.r T5_1.l.l ([2350885107711020374] ++ tail) = some tail from by
      intro tail
      rfl) suffix7371
  | decide +kernel

theorem ok_root_4_5_1_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.l T2_11.r.l T3_4.l.l T4_5.r.r T5_1.l.r suffix7371 = some suffix7372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.l T2_11.r.l T3_4.l.l T4_5.r.r T5_1.l.r ([2693159014234729670] ++ tail) = some tail from by
      intro tail
      rfl) suffix7372
  | decide +kernel

theorem ok_root_4_5_1_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.l T2_11.r.l T3_4.l.r T4_5.r.l T5_1.l.l suffix7372 = some suffix7381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.l T2_11.r.l T3_4.l.r T4_5.r.l T5_1.l.l ([0, 607, 607, 607, 607, 607, 607, 607, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix7381
  | decide +kernel

theorem ok_root_4_5_1_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.l T2_11.r.l T3_4.l.r T4_5.r.l T5_1.l.r suffix7381 = some suffix7382 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.l T2_11.r.l T3_4.l.r T4_5.r.l T5_1.l.r ([4192901128005169150] ++ tail) = some tail from by
      intro tail
      rfl) suffix7382
  | decide +kernel

theorem ok_root_4_5_1_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.l T2_11.r.l T3_4.l.r T4_5.r.r T5_1.l.l suffix7382 = some suffix7400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.l T2_11.r.l T3_4.l.r T4_5.r.r T5_1.l.l ([0, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 3116497402202918198, 607, 607, 607, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix7400
  | decide +kernel

theorem ok_root_4_5_1_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.l T2_11.r.l T3_4.l.r T4_5.r.r T5_1.l.r suffix7400 = some suffix7401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.l T2_11.r.l T3_4.l.r T4_5.r.r T5_1.l.r ([4238039149471259762] ++ tail) = some tail from by
      intro tail
      rfl) suffix7401
  | decide +kernel

theorem ok_root_4_5_1_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.l T2_11.r.r T3_4.l.l T4_5.r.l T5_1.l.l suffix7401 = some suffix7401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.l T2_11.r.r T3_4.l.l T4_5.r.l T5_1.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7401
  | decide +kernel

theorem ok_root_4_5_1_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.l T2_11.r.r T3_4.l.l T4_5.r.l T5_1.l.r suffix7401 = some suffix7401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.l T2_11.r.r T3_4.l.l T4_5.r.l T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7401
  | decide +kernel

theorem ok_root_4_5_1_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.l T2_11.r.r T3_4.l.l T4_5.r.r T5_1.l.l suffix7401 = some suffix7402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.l T2_11.r.r T3_4.l.l T4_5.r.r T5_1.l.l ([1846481343973109462] ++ tail) = some tail from by
      intro tail
      rfl) suffix7402
  | decide +kernel

theorem ok_root_4_5_1_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.l T2_11.r.r T3_4.l.l T4_5.r.r T5_1.l.r suffix7402 = some suffix7402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.l T2_11.r.r T3_4.l.l T4_5.r.r T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7402
  | decide +kernel

theorem ok_root_4_5_1_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.l T2_11.r.r T3_4.l.r T4_5.r.l T5_1.l.l suffix7402 = some suffix7402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.l T2_11.r.r T3_4.l.r T4_5.r.l T5_1.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7402
  | decide +kernel

theorem ok_root_4_5_1_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.l T2_11.r.r T3_4.l.r T4_5.r.l T5_1.l.r suffix7402 = some suffix7402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.l T2_11.r.r T3_4.l.r T4_5.r.l T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7402
  | decide +kernel

theorem ok_root_4_5_1_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.l T2_11.r.r T3_4.l.r T4_5.r.r T5_1.l.l suffix7402 = some suffix7403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.l T2_11.r.r T3_4.l.r T4_5.r.r T5_1.l.l ([1595255038882545486] ++ tail) = some tail from by
      intro tail
      rfl) suffix7403
  | decide +kernel

theorem ok_root_4_5_1_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.l T2_11.r.r T3_4.l.r T4_5.r.r T5_1.l.r suffix7403 = some suffix7404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.l T2_11.r.r T3_4.l.r T4_5.r.r T5_1.l.r ([2621487385572286462] ++ tail) = some tail from by
      intro tail
      rfl) suffix7404
  | decide +kernel

theorem ok_root_4_5_1_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.r T2_11.r.l T3_4.l.l T4_5.r.l T5_1.l.l suffix7404 = some suffix7436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.r T2_11.r.l T3_4.l.l T4_5.r.l T5_1.l.l ([0, 607, 607, 379, 607, 607, 607, 379, 379, 607, 607, 1075, 607, 607, 607, 607, 607, 607, 379, 379, 419, 607, 379, 379, 607, 1075, 607, 1075, 607, 607, 607, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix7436
  | decide +kernel

theorem ok_root_4_5_1_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.r T2_11.r.l T3_4.l.l T4_5.r.l T5_1.l.r suffix7436 = some suffix7451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.r T2_11.r.l T3_4.l.l T4_5.r.l T5_1.l.r ([0, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 379, 1075, 1075, 1075, 1075, 1075] ++ tail) = some tail from by
      intro tail
      rfl) suffix7451
  | decide +kernel

theorem ok_root_4_5_1_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.r T2_11.r.l T3_4.l.l T4_5.r.r T5_1.l.l suffix7451 = some suffix7484 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.r T2_11.r.l T3_4.l.l T4_5.r.r T5_1.l.l ([0, 379, 379, 379, 379, 379, 379, 379, 379, 607, 1075, 17, 1075, 607, 607, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix7484
  | decide +kernel

theorem ok_root_4_5_1_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.r T2_11.r.l T3_4.l.l T4_5.r.r T5_1.l.r suffix7484 = some suffix7505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.r T2_11.r.l T3_4.l.l T4_5.r.r T5_1.l.r ([0, 1075, 379, 379, 379, 1075, 17, 379, 1075, 379, 379, 379, 379, 379, 1075, 1075, 379, 379, 1075, 379, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix7505
  | decide +kernel

theorem ok_root_4_5_1_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.r T2_11.r.l T3_4.l.r T4_5.r.l T5_1.l.l suffix7505 = some suffix7538 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.r T2_11.r.l T3_4.l.r T4_5.r.l T5_1.l.l ([0, 607, 607, 379, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 419, 419, 379, 379, 419, 419, 379, 379, 419, 419, 607, 607, 419, 419, 607, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix7538
  | decide +kernel

theorem ok_root_4_5_1_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.r T2_11.r.l T3_4.l.r T4_5.r.l T5_1.l.r suffix7538 = some suffix7559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.r T2_11.r.l T3_4.l.r T4_5.r.l T5_1.l.r ([0, 607, 607, 607, 607, 607, 607, 419, 3679448045600324726, 379, 1075, 419, 9, 607, 4554752616227149778, 607, 607, 1075, 419, 607, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7559
  | decide +kernel

theorem ok_root_4_5_1_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.r T2_11.r.l T3_4.l.r T4_5.r.r T5_1.l.l suffix7559 = some suffix7592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.r T2_11.r.l T3_4.l.r T4_5.r.r T5_1.l.l ([0, 379, 379, 379, 379, 379, 379, 379, 379, 607, 607, 379, 379, 607, 607, 607, 607, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix7592
  | decide +kernel

theorem ok_root_4_5_1_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.r T2_11.r.l T3_4.l.r T4_5.r.r T5_1.l.r suffix7592 = some suffix7617 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.r T2_11.r.l T3_4.l.r T4_5.r.r T5_1.l.r ([0, 379, 379, 607, 379, 607, 3098483677742722514, 607, 607, 379, 379, 379, 379, 379, 379, 379, 379, 379, 1075, 379, 379, 379, 9, 379, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix7617
  | decide +kernel

theorem ok_root_4_5_1_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.r T2_11.r.r T3_4.l.l T4_5.r.l T5_1.l.l suffix7617 = some suffix7618 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.r T2_11.r.r T3_4.l.l T4_5.r.l T5_1.l.l ([1612619112119709694] ++ tail) = some tail from by
      intro tail
      rfl) suffix7618
  | decide +kernel

theorem ok_root_4_5_1_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.r T2_11.r.r T3_4.l.l T4_5.r.l T5_1.l.r suffix7618 = some suffix7620 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.r T2_11.r.r T3_4.l.l T4_5.r.l T5_1.l.r ([0, 1075] ++ tail) = some tail from by
      intro tail
      rfl) suffix7620
  | decide +kernel

theorem ok_root_4_5_1_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.r T2_11.r.r T3_4.l.l T4_5.r.r T5_1.l.l suffix7620 = some suffix7621 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.r T2_11.r.r T3_4.l.l T4_5.r.r T5_1.l.l ([1257306511285608446] ++ tail) = some tail from by
      intro tail
      rfl) suffix7621
  | decide +kernel

theorem ok_root_4_5_1_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.r T2_11.r.r T3_4.l.l T4_5.r.r T5_1.l.r suffix7621 = some suffix7628 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.r T2_11.r.r T3_4.l.l T4_5.r.r T5_1.l.r ([0, 1075, 1075, 1075, 1075, 1075, 1075] ++ tail) = some tail from by
      intro tail
      rfl) suffix7628
  | decide +kernel

theorem ok_root_4_5_1_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.r T2_11.r.r T3_4.l.r T4_5.r.l T5_1.l.l suffix7628 = some suffix7641 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.r T2_11.r.r T3_4.l.r T4_5.r.l T5_1.l.l ([0, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix7641
  | decide +kernel

theorem ok_root_4_5_1_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.r T2_11.r.r T3_4.l.r T4_5.r.l T5_1.l.r suffix7641 = some suffix7644 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.r T2_11.r.r T3_4.l.r T4_5.r.l T5_1.l.r ([0, 607, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix7644
  | decide +kernel

theorem ok_root_4_5_1_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.r T2_11.r.r T3_4.l.r T4_5.r.r T5_1.l.l suffix7644 = some suffix7669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.r T2_11.r.r T3_4.l.r T4_5.r.r T5_1.l.l ([0, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 379, 607, 607, 607, 607, 607, 607, 607, 1075, 607, 607, 607, 607] ++ tail) = some tail from by
      intro tail
      rfl) suffix7669
  | decide +kernel

theorem ok_root_4_5_1_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.r T2_11.r.r T3_4.l.r T4_5.r.r T5_1.l.r suffix7669 = some suffix7688 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.r T2_11.r.r T3_4.l.r T4_5.r.r T5_1.l.r ([0, 2729869350741979134, 2594260383954534254, 607, 3004641897747168510, 607, 1075, 1075, 1075, 607, 1075, 607, 9, 1075, 1075, 1075, 607, 2126875196626120262, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7688
  | decide +kernel

theorem ok_root_4_5_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_1.l.v) T1_2.l T2_11.r T3_4.l T4_5.r T5_1.l suffix7367 = some suffix7688 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.l T2_11.r T3_4.l T4_5.r T5_1.l suffix7368 = some suffix7688
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7404)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7401)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7372)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7370)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7369)
            · exact ok_root_4_5_1_b10_b0
            · exact ok_root_4_5_1_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7371)
            · exact ok_root_4_5_1_b10_b2
            · exact ok_root_4_5_1_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7382)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7381)
            · exact ok_root_4_5_1_b10_b4
            · exact ok_root_4_5_1_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7400)
            · exact ok_root_4_5_1_b10_b6
            · exact ok_root_4_5_1_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7402)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7401)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7401)
            · exact ok_root_4_5_1_b10_b8
            · exact ok_root_4_5_1_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7402)
            · exact ok_root_4_5_1_b10_b10
            · exact ok_root_4_5_1_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7402)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7402)
            · exact ok_root_4_5_1_b10_b12
            · exact ok_root_4_5_1_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7403)
            · exact ok_root_4_5_1_b10_b14
            · exact ok_root_4_5_1_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7617)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7505)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7451)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7436)
            · exact ok_root_4_5_1_b10_b16
            · exact ok_root_4_5_1_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7484)
            · exact ok_root_4_5_1_b10_b18
            · exact ok_root_4_5_1_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7559)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7538)
            · exact ok_root_4_5_1_b10_b20
            · exact ok_root_4_5_1_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7592)
            · exact ok_root_4_5_1_b10_b22
            · exact ok_root_4_5_1_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7628)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7620)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7618)
            · exact ok_root_4_5_1_b10_b24
            · exact ok_root_4_5_1_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7621)
            · exact ok_root_4_5_1_b10_b26
            · exact ok_root_4_5_1_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7644)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7641)
            · exact ok_root_4_5_1_b10_b28
            · exact ok_root_4_5_1_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7669)
            · exact ok_root_4_5_1_b10_b30
            · exact ok_root_4_5_1_b10_b31

theorem ok_root_4_5_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_1.r.v) T1_2.l T2_11.r T3_4.l T4_5.r T5_1.r suffix7688 = some suffix7695 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_1.r.v) T1_2.l T2_11.r T3_4.l T4_5.r T5_1.r ([0, 3170540772253490478, 3143520679217630994, 4607928619036310846, 4382010303018744934, 2378554375030550526, 3297860221281815918] ++ tail) = some tail from by
      intro tail
      rfl) suffix7695
  | decide +kernel

theorem ok_root_4_5_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_1.l.v) T1_2.l T2_11.r T3_4.r T4_5.l T5_1.l suffix7695 = some suffix7704 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_1.l.v) T1_2.l T2_11.r T3_4.r T4_5.l T5_1.l ([0, 0, 419, 419, 419, 419, 419, 419, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7704
  | decide +kernel

theorem ok_root_4_5_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_1.r.v) T1_2.l T2_11.r T3_4.r T4_5.l T5_1.r suffix7704 = some suffix7704 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_1.r.v) T1_2.l T2_11.r T3_4.r T4_5.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7704
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_11
