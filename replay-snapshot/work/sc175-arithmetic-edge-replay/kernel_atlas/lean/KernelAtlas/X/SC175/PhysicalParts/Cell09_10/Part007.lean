import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell09_10.Part006

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_1_8_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.l T3_3.l.l T4_1.r.r T5_8.r.r suffix8688 = some suffix8721 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.l T3_3.l.l T4_1.r.r T5_8.r.r ([0, 95, 95, 483, 483, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 699, 1247, 699, 699, 95, 95, 699, 1247, 95, 95, 483, 483, 95, 95, 483, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix8721
  | decide +kernel

theorem ok_root_3_1_8_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.l T3_3.l.r T4_1.r.l T5_8.r.l suffix8721 = some suffix8750 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.l T3_3.l.r T4_1.r.l T5_8.r.l ([0, 95, 95, 95, 95, 95, 1247, 95, 95, 95, 95, 95, 95, 95, 95, 95, 17, 95, 1247, 95, 1247, 1247, 9, 95, 1247, 95, 95, 1247, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix8750
  | decide +kernel

theorem ok_root_3_1_8_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.l T3_3.l.r T4_1.r.l T5_8.r.r suffix8750 = some suffix8776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.l T3_3.l.r T4_1.r.l T5_8.r.r ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix8776
  | decide +kernel

theorem ok_root_3_1_8_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.l T3_3.l.r T4_1.r.r T5_8.r.l suffix8776 = some suffix8809 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.l T3_3.l.r T4_1.r.r T5_8.r.l ([0, 1247, 95, 1247, 1247, 1247, 95, 1247, 1247, 95, 95, 1247, 95, 1247, 95, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 95, 699, 699, 1247, 1247, 1247, 1247] ++ tail) = some tail from by
      intro tail
      rfl) suffix8809
  | decide +kernel

theorem ok_root_3_1_8_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.l T3_3.l.r T4_1.r.r T5_8.r.r suffix8809 = some suffix8842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.l T3_3.l.r T4_1.r.r T5_8.r.r ([0, 95, 95, 95, 95, 95, 95, 1247, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 1247, 1247, 1247, 95, 1247, 1247, 95, 95, 95, 95, 95, 95, 1247, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix8842
  | decide +kernel

theorem ok_root_3_1_8_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.r T3_3.l.l T4_1.r.l T5_8.r.l suffix8842 = some suffix8875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.r T3_3.l.l T4_1.r.l T5_8.r.l ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 699, 95, 95, 95, 95, 95, 699, 95, 699, 95, 699, 95, 699, 95, 699, 699, 699, 699, 699, 95, 699, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix8875
  | decide +kernel

theorem ok_root_3_1_8_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.r T3_3.l.l T4_1.r.l T5_8.r.r suffix8875 = some suffix8908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.r T3_3.l.l T4_1.r.l T5_8.r.r ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix8908
  | decide +kernel

theorem ok_root_3_1_8_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.r T3_3.l.l T4_1.r.r T5_8.r.l suffix8908 = some suffix8941 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.r T3_3.l.l T4_1.r.r T5_8.r.l ([0, 699, 95, 699, 347, 95, 95, 699, 95, 699, 95, 699, 347, 699, 95, 699, 483, 699, 699, 699, 699, 699, 95, 699, 699, 699, 699, 699, 699, 699, 699, 699, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix8941
  | decide +kernel

theorem ok_root_3_1_8_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.r T3_3.l.l T4_1.r.r T5_8.r.r suffix8941 = some suffix8974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.r T3_3.l.l T4_1.r.r T5_8.r.r ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 347, 95, 95, 95, 95, 95, 95, 95, 483, 483, 95, 95, 95, 95, 483, 95, 483, 347, 95, 95, 483, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix8974
  | decide +kernel

theorem ok_root_3_1_8_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.r T3_3.l.r T4_1.r.l T5_8.r.l suffix8974 = some suffix9005 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.r T3_3.l.r T4_1.r.l T5_8.r.l ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 9, 95, 9, 95, 9, 95, 1247, 95, 95, 1247, 95, 9, 95, 699, 95, 9, 9, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix9005
  | decide +kernel

theorem ok_root_3_1_8_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.r T3_3.l.r T4_1.r.l T5_8.r.r suffix9005 = some suffix9038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.r T3_3.l.r T4_1.r.l T5_8.r.r ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix9038
  | decide +kernel

theorem ok_root_3_1_8_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.r T3_3.l.r T4_1.r.r T5_8.r.l suffix9038 = some suffix9071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.l.r T3_3.l.r T4_1.r.r T5_8.r.l ([0, 95, 95, 699, 95, 1247, 95, 1247, 95, 699, 95, 699, 95, 1247, 95, 1247, 1247, 699, 95, 699, 699, 1247, 95, 1247, 1247, 699, 95, 699, 699, 1247, 1247, 1247, 699] ++ tail) = some tail from by
      intro tail
      rfl) suffix9071
  | decide +kernel

theorem ok_root_3_1_8_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.r T3_3.l.r T4_1.r.r T5_8.r.r suffix9071 = some suffix9104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.l.r T3_3.l.r T4_1.r.r T5_8.r.r ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix9104
  | decide +kernel

theorem ok_root_3_1_8_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.l T3_3.l.l T4_1.r.l T5_8.r.l suffix9104 = some suffix9105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.l T3_3.l.l T4_1.r.l T5_8.r.l ([2229041280206310386] ++ tail) = some tail from by
      intro tail
      rfl) suffix9105
  | decide +kernel

theorem ok_root_3_1_8_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.l T3_3.l.l T4_1.r.l T5_8.r.r suffix9105 = some suffix9106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.l T3_3.l.l T4_1.r.l T5_8.r.r ([2967868301932711334] ++ tail) = some tail from by
      intro tail
      rfl) suffix9106
  | decide +kernel

theorem ok_root_3_1_8_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.l T3_3.l.l T4_1.r.r T5_8.r.l suffix9106 = some suffix9107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.l T3_3.l.l T4_1.r.r T5_8.r.l ([2517508296641325522] ++ tail) = some tail from by
      intro tail
      rfl) suffix9107
  | decide +kernel

theorem ok_root_3_1_8_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.l T3_3.l.l T4_1.r.r T5_8.r.r suffix9107 = some suffix9108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.l T3_3.l.l T4_1.r.r T5_8.r.r ([3264683124710992650] ++ tail) = some tail from by
      intro tail
      rfl) suffix9108
  | decide +kernel

theorem ok_root_3_1_8_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.l T3_3.l.r T4_1.r.l T5_8.r.l suffix9108 = some suffix9109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.l T3_3.l.r T4_1.r.l T5_8.r.l ([2471980977113451290] ++ tail) = some tail from by
      intro tail
      rfl) suffix9109
  | decide +kernel

theorem ok_root_3_1_8_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.l T3_3.l.r T4_1.r.l T5_8.r.r suffix9109 = some suffix9110 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.l T3_3.l.r T4_1.r.l T5_8.r.r ([3021648254545046686] ++ tail) = some tail from by
      intro tail
      rfl) suffix9110
  | decide +kernel

theorem ok_root_3_1_8_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.l T3_3.l.r T4_1.r.r T5_8.r.l suffix9110 = some suffix9111 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.l T3_3.l.r T4_1.r.r T5_8.r.l ([2832760884334684394] ++ tail) = some tail from by
      intro tail
      rfl) suffix9111
  | decide +kernel

theorem ok_root_3_1_8_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.l T3_3.l.r T4_1.r.r T5_8.r.r suffix9111 = some suffix9112 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.l T3_3.l.r T4_1.r.r T5_8.r.r ([3584861219273108170] ++ tail) = some tail from by
      intro tail
      rfl) suffix9112
  | decide +kernel

theorem ok_root_3_1_8_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.r T3_3.l.l T4_1.r.l T5_8.r.l suffix9112 = some suffix9113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.r T3_3.l.l T4_1.r.l T5_8.r.l ([1508008707494448090] ++ tail) = some tail from by
      intro tail
      rfl) suffix9113
  | decide +kernel

theorem ok_root_3_1_8_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.r T3_3.l.l T4_1.r.l T5_8.r.r suffix9113 = some suffix9114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.r T3_3.l.l T4_1.r.l T5_8.r.r ([2138652808698621222] ++ tail) = some tail from by
      intro tail
      rfl) suffix9114
  | decide +kernel

theorem ok_root_3_1_8_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.r T3_3.l.l T4_1.r.r T5_8.r.l suffix9114 = some suffix9146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.r T3_3.l.l T4_1.r.r T5_8.r.l ([0, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699] ++ tail) = some tail from by
      intro tail
      rfl) suffix9146
  | decide +kernel

theorem ok_root_3_1_8_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.r T3_3.l.l T4_1.r.r T5_8.r.r suffix9146 = some suffix9178 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.r T3_3.l.l T4_1.r.r T5_8.r.r ([0, 699, 483, 699, 483, 699, 483, 699, 483, 699, 483, 699, 483, 699, 483, 483, 483, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699] ++ tail) = some tail from by
      intro tail
      rfl) suffix9178
  | decide +kernel

theorem ok_root_3_1_8_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.r T3_3.l.r T4_1.r.l T5_8.r.l suffix9178 = some suffix9179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.r T3_3.l.r T4_1.r.l T5_8.r.l ([1877154497976093482] ++ tail) = some tail from by
      intro tail
      rfl) suffix9179
  | decide +kernel

theorem ok_root_3_1_8_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.r T3_3.l.r T4_1.r.l T5_8.r.r suffix9179 = some suffix9180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.r T3_3.l.r T4_1.r.l T5_8.r.r ([2336626809356799046] ++ tail) = some tail from by
      intro tail
      rfl) suffix9180
  | decide +kernel

theorem ok_root_3_1_8_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.r T3_3.l.r T4_1.r.r T5_8.r.l suffix9180 = some suffix9210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.l.r T3_3.l.r T4_1.r.r T5_8.r.l ([0, 699, 699, 699, 699, 1247, 1247, 1247, 1247, 699, 699, 699, 699, 1247, 1247, 1247, 699, 9, 699, 699, 699, 1247, 1247, 1247, 699, 699, 699, 9, 1247, 699] ++ tail) = some tail from by
      intro tail
      rfl) suffix9210
  | decide +kernel

theorem ok_root_3_1_8_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.r T3_3.l.r T4_1.r.r T5_8.r.r suffix9210 = some suffix9243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.l.r T3_3.l.r T4_1.r.r T5_8.r.r ([0, 699, 95, 699, 483, 1247, 95, 1247, 483, 699, 95, 483, 483, 1247, 95, 699, 483, 699, 2688417066491653606, 699, 699, 1247, 9, 1247, 1247, 699, 699, 699, 699, 9, 9, 699, 699] ++ tail) = some tail from by
      intro tail
      rfl) suffix9243
  | decide +kernel

theorem ok_root_3_1_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.l.v).add T4_1.r.v).add T5_8.r.v) T1_9.r T2_10.l T3_3.l T4_1.r T5_8.r suffix8590 = some suffix9243 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.r T2_10.l T3_3.l T4_1.r T5_8.r suffix8591 = some suffix9243
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9104)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8842)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8721)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8655)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8624)
            · exact ok_root_3_1_8_b19_b0
            · exact ok_root_3_1_8_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8688)
            · exact ok_root_3_1_8_b19_b2
            · exact ok_root_3_1_8_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8750)
            · exact ok_root_3_1_8_b19_b4
            · exact ok_root_3_1_8_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8809)
            · exact ok_root_3_1_8_b19_b6
            · exact ok_root_3_1_8_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8974)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8908)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8875)
            · exact ok_root_3_1_8_b19_b8
            · exact ok_root_3_1_8_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8941)
            · exact ok_root_3_1_8_b19_b10
            · exact ok_root_3_1_8_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9038)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9005)
            · exact ok_root_3_1_8_b19_b12
            · exact ok_root_3_1_8_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9071)
            · exact ok_root_3_1_8_b19_b14
            · exact ok_root_3_1_8_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9112)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9108)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9105)
            · exact ok_root_3_1_8_b19_b16
            · exact ok_root_3_1_8_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9107)
            · exact ok_root_3_1_8_b19_b18
            · exact ok_root_3_1_8_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9110)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9109)
            · exact ok_root_3_1_8_b19_b20
            · exact ok_root_3_1_8_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9111)
            · exact ok_root_3_1_8_b19_b22
            · exact ok_root_3_1_8_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9178)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9114)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9113)
            · exact ok_root_3_1_8_b19_b24
            · exact ok_root_3_1_8_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9146)
            · exact ok_root_3_1_8_b19_b26
            · exact ok_root_3_1_8_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9180)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9179)
            · exact ok_root_3_1_8_b19_b28
            · exact ok_root_3_1_8_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9210)
            · exact ok_root_3_1_8_b19_b30
            · exact ok_root_3_1_8_b19_b31

theorem ok_root_3_1_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.r.v).add T4_1.l.v).add T5_8.l.v) T1_9.r T2_10.l T3_3.r T4_1.l T5_8.l suffix9243 = some suffix9243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.r.v).add T4_1.l.v).add T5_8.l.v) T1_9.r T2_10.l T3_3.r T4_1.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9243
  | decide +kernel

theorem ok_root_3_1_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.r.v).add T4_1.l.v).add T5_8.r.v) T1_9.r T2_10.l T3_3.r T4_1.l T5_8.r suffix9243 = some suffix9244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.r.v).add T4_1.l.v).add T5_8.r.v) T1_9.r T2_10.l T3_3.r T4_1.l T5_8.r ([2948444204887075506] ++ tail) = some tail from by
      intro tail
      rfl) suffix9244
  | decide +kernel

theorem ok_root_3_1_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.r.v).add T4_1.r.v).add T5_8.l.v) T1_9.r T2_10.l T3_3.r T4_1.r T5_8.l suffix9244 = some suffix9250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.r.v).add T4_1.r.v).add T5_8.l.v) T1_9.r T2_10.l T3_3.r T4_1.r T5_8.l ([0, 2462772197863860306, 2940760663014482502, 1697064139843892442, 2607168500139525850, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix9250
  | decide +kernel

theorem ok_root_3_1_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.r.v).add T4_1.r.v).add T5_8.r.v) T1_9.r T2_10.l T3_3.r T4_1.r T5_8.r suffix9250 = some suffix9402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_3.r.v).add T4_1.r.v).add T5_8.r.v) T1_9.r T2_10.l T3_3.r T4_1.r T5_8.r ([0, 2931260581901593010, 3647525929892985770, 4035223466576572662, 0, 1247, 95, 1247, 1247, 95, 95, 1247, 95, 1247, 4530230414035393606, 1247, 1247, 1247, 1247, 1247, 1247, 95, 1247, 1247, 1247, 3990185554884214238, 1247, 1247, 3953938388668302418, 4611357814555457210, 2174216512299182618, 0, 95, 95, 95, 95, 9, 95, 95, 95, 95, 95, 1139, 1139, 95, 95, 95, 95, 95, 9, 9, 95, 95, 95, 9, 0, 1247, 95, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 9, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 1247, 9, 1247, 0, 95, 95, 95, 95, 1247, 95, 1247, 1247, 95, 95, 95, 95, 1139, 95, 1247, 1139, 95, 95, 1247, 95, 1247, 9, 1247, 1247, 95, 95, 1247, 95, 9, 9, 1247, 1247, 9, 2777822179468043810, 4006922801743733798, 9, 9, 3039671921594640434, 3719969843363342858, 3665628169074239826, 9, 9, 2228514442338298106, 0, 1247, 1247, 1247, 1247, 9, 9, 1247, 1247, 1247, 1247, 1247, 483, 9, 1247, 1247, 9, 9, 1247, 1247, 1247, 1247, 9, 1247, 1247, 1247, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix9402
  | decide +kernel

theorem ok_root_3_1_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.l.v).add T4_1.l.v).add T5_8.l.v) T1_9.r T2_10.r T3_3.l T4_1.l T5_8.l suffix9402 = some suffix9403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.l.v).add T4_1.l.v).add T5_8.l.v) T1_9.r T2_10.r T3_3.l T4_1.l T5_8.l ([1219115136852871906] ++ tail) = some tail from by
      intro tail
      rfl) suffix9403
  | decide +kernel

theorem ok_root_3_1_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.l.v).add T4_1.l.v).add T5_8.r.v) T1_9.r T2_10.r T3_3.l T4_1.l T5_8.r suffix9403 = some suffix9410 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.l.v).add T4_1.l.v).add T5_8.r.v) T1_9.r T2_10.r T3_3.l T4_1.l T5_8.r ([0, 926556988444757102, 1516528196032408958, 9, 1813677870638099678, 1016373980193729846, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix9410
  | decide +kernel

theorem ok_root_3_1_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.l.v).add T4_1.r.v).add T5_8.l.v) T1_9.r T2_10.r T3_3.l T4_1.r T5_8.l suffix9410 = some suffix9417 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.l.v).add T4_1.r.v).add T5_8.l.v) T1_9.r T2_10.r T3_3.l T4_1.r T5_8.l ([0, 7655964223470170, 7224956387112962, 467146262600350226, 7577117239580474, 7787617982052762, 503372735489341762] ++ tail) = some tail from by
      intro tail
      rfl) suffix9417
  | decide +kernel

theorem ok_root_3_1_8_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.r.l T3_3.l.l T4_1.r.l T5_8.r.l suffix9418 = some suffix9419 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.r.l T3_3.l.l T4_1.r.l T5_8.r.l ([386081276033960922] ++ tail) = some tail from by
      intro tail
      rfl) suffix9419
  | decide +kernel

theorem ok_root_3_1_8_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.r.l T3_3.l.l T4_1.r.l T5_8.r.r suffix9419 = some suffix9452 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.r.l T3_3.l.l T4_1.r.l T5_8.r.r ([0, 95, 95, 95, 95, 95, 95, 95, 95, 593453335150455934, 1139, 699, 483, 1139, 1139, 483, 483, 699, 1580075063265144214, 699, 483, 9, 95, 95, 95, 845742686234717318, 1219646682004942102, 699, 699, 9, 9, 699, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix9452
  | decide +kernel

theorem ok_root_3_1_8_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.r.l T3_3.l.l T4_1.r.r T5_8.r.l suffix9452 = some suffix9485 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.r.l T3_3.l.l T4_1.r.r T5_8.r.l ([0, 699, 483, 699, 347, 699, 483, 699, 483, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699] ++ tail) = some tail from by
      intro tail
      rfl) suffix9485
  | decide +kernel

theorem ok_root_3_1_8_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.r.l T3_3.l.l T4_1.r.r T5_8.r.r suffix9485 = some suffix9518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.r.l T3_3.l.l T4_1.r.r T5_8.r.r ([0, 347, 95, 347, 347, 95, 95, 347, 95, 483, 347, 347, 347, 483, 483, 483, 347, 483, 483, 483, 347, 483, 95, 483, 483, 699, 483, 483, 483, 483, 483, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix9518
  | decide +kernel

theorem ok_root_3_1_8_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.r.l T3_3.l.r T4_1.r.l T5_8.r.l suffix9518 = some suffix9519 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.r.l T3_3.l.r T4_1.r.l T5_8.r.l ([1034555564600535810] ++ tail) = some tail from by
      intro tail
      rfl) suffix9519
  | decide +kernel

theorem ok_root_3_1_8_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.r.l T3_3.l.r T4_1.r.l T5_8.r.r suffix9519 = some suffix9551 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.r.l T3_3.l.r T4_1.r.l T5_8.r.r ([0, 95, 95, 95, 95, 95, 95, 95, 95, 1139, 1139, 1139, 95, 1139, 1139, 1139, 95, 95, 95, 95, 95, 1139, 95, 95, 95, 1139, 1139, 1139, 483, 1139, 1139, 1139] ++ tail) = some tail from by
      intro tail
      rfl) suffix9551
  | decide +kernel

theorem ok_root_3_1_8_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.r.l T3_3.l.r T4_1.r.r T5_8.r.l suffix9551 = some suffix9582 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.r.l T3_3.l.r T4_1.r.r T5_8.r.l ([0, 699, 95, 699, 483, 7462699268389346, 1139, 1247, 1139, 7163641156917578, 699, 699, 699, 9, 1139, 6838340673853402, 1139, 699, 699, 699, 699, 9, 1247, 1247, 699, 699, 699, 699, 699, 1139, 699] ++ tail) = some tail from by
      intro tail
      rfl) suffix9582
  | decide +kernel

theorem ok_root_3_1_8_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.r.l T3_3.l.r T4_1.r.r T5_8.r.r suffix9582 = some suffix9615 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.r.l T3_3.l.r T4_1.r.r T5_8.r.r ([0, 95, 95, 95, 95, 95, 95, 95, 95, 483, 95, 483, 483, 483, 95, 483, 483, 95, 95, 483, 95, 95, 95, 483, 95, 483, 483, 483, 483, 1139, 483, 483, 483] ++ tail) = some tail from by
      intro tail
      rfl) suffix9615
  | decide +kernel

theorem ok_root_3_1_8_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.r.r T3_3.l.l T4_1.r.l T5_8.r.l suffix9615 = some suffix9616 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.r.r T3_3.l.l T4_1.r.l T5_8.r.l ([7365873517034354] ++ tail) = some tail from by
      intro tail
      rfl) suffix9616
  | decide +kernel

theorem ok_root_3_1_8_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.r.r T3_3.l.l T4_1.r.l T5_8.r.r suffix9616 = some suffix9617 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.r.r T3_3.l.l T4_1.r.l T5_8.r.r ([484720822098578750] ++ tail) = some tail from by
      intro tail
      rfl) suffix9617
  | decide +kernel

theorem ok_root_3_1_8_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.r.r T3_3.l.l T4_1.r.r T5_8.r.l suffix9617 = some suffix9618 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.r.r T3_3.l.l T4_1.r.r T5_8.r.l ([6811746181683578] ++ tail) = some tail from by
      intro tail
      rfl) suffix9618
  | decide +kernel

theorem ok_root_3_1_8_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.r.r T3_3.l.l T4_1.r.r T5_8.r.r suffix9618 = some suffix9643 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.r.r T3_3.l.l T4_1.r.r T5_8.r.r ([0, 699, 483, 699, 483, 699, 483, 483, 483, 7110924593945186, 6398673696446610, 1139, 1139, 6609745510537234, 1139, 699, 699, 699, 483, 699, 483, 699, 483, 34748033483717546, 699] ++ tail) = some tail from by
      intro tail
      rfl) suffix9643
  | decide +kernel

theorem ok_root_3_1_8_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.r.r T3_3.l.r T4_1.r.l T5_8.r.l suffix9643 = some suffix9644 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.l T2_10.r.r T3_3.l.r T4_1.r.l T5_8.r.l ([376766578595748674] ++ tail) = some tail from by
      intro tail
      rfl) suffix9644
  | decide +kernel

theorem ok_root_3_1_8_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.r.r T3_3.l.r T4_1.r.l T5_8.r.r suffix9644 = some suffix9645 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.l T2_10.r.r T3_3.l.r T4_1.r.l T5_8.r.r ([1043193473977093190] ++ tail) = some tail from by
      intro tail
      rfl) suffix9645
  | decide +kernel

theorem ok_root_3_1_8_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.r.r T3_3.l.r T4_1.r.r T5_8.r.l suffix9645 = some suffix9646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.l T2_10.r.r T3_3.l.r T4_1.r.r T5_8.r.l ([7049497812678962] ++ tail) = some tail from by
      intro tail
      rfl) suffix9646
  | decide +kernel

theorem ok_root_3_1_8_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.r.r T3_3.l.r T4_1.r.r T5_8.r.r suffix9646 = some suffix9673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.l T2_10.r.r T3_3.l.r T4_1.r.r T5_8.r.r ([0, 1139, 483, 483, 483, 1139, 483, 1139, 483, 1139, 1139, 1139, 483, 1139, 1139, 699, 483, 699, 483, 1139, 483, 1139, 483, 1139, 1139, 1139, 1139] ++ tail) = some tail from by
      intro tail
      rfl) suffix9673
  | decide +kernel

theorem ok_root_3_1_8_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.r.l T3_3.l.l T4_1.r.l T5_8.r.l suffix9673 = some suffix9674 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.r.l T3_3.l.l T4_1.r.l T5_8.r.l ([899715461479631834] ++ tail) = some tail from by
      intro tail
      rfl) suffix9674
  | decide +kernel

theorem ok_root_3_1_8_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.r.l T3_3.l.l T4_1.r.l T5_8.r.r suffix9674 = some suffix9675 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.r.l T3_3.l.l T4_1.r.l T5_8.r.r ([1498746541801024710] ++ tail) = some tail from by
      intro tail
      rfl) suffix9675
  | decide +kernel

theorem ok_root_3_1_8_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.r.l T3_3.l.l T4_1.r.r T5_8.r.l suffix9675 = some suffix9676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.r.l T3_3.l.l T4_1.r.r T5_8.r.l ([242233956478876434] ++ tail) = some tail from by
      intro tail
      rfl) suffix9676
  | decide +kernel

theorem ok_root_3_1_8_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.r.l T3_3.l.l T4_1.r.r T5_8.r.r suffix9676 = some suffix9702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.r.l T3_3.l.l T4_1.r.r T5_8.r.r ([0, 699, 483, 699, 483, 699, 483, 483, 483, 699, 699, 699, 483, 699, 483, 699, 483, 699, 699, 699, 699, 699, 699, 699, 699, 699] ++ tail) = some tail from by
      intro tail
      rfl) suffix9702
  | decide +kernel

theorem ok_root_3_1_8_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.r.l T3_3.l.r T4_1.r.l T5_8.r.l suffix9702 = some suffix9703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.r.l T3_3.l.r T4_1.r.l T5_8.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix9703
  | decide +kernel

theorem ok_root_3_1_8_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.r.l T3_3.l.r T4_1.r.l T5_8.r.r suffix9703 = some suffix9704 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.r.l T3_3.l.r T4_1.r.l T5_8.r.r ([1804877096101825558] ++ tail) = some tail from by
      intro tail
      rfl) suffix9704
  | decide +kernel

theorem ok_root_3_1_8_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.r.l T3_3.l.r T4_1.r.r T5_8.r.l suffix9704 = some suffix9705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.r.l T3_3.l.r T4_1.r.r T5_8.r.l ([1034788334648412706] ++ tail) = some tail from by
      intro tail
      rfl) suffix9705
  | decide +kernel

theorem ok_root_3_1_8_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.r.l T3_3.l.r T4_1.r.r T5_8.r.r suffix9705 = some suffix9737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.l.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.r.l T3_3.l.r T4_1.r.r T5_8.r.r ([0, 699, 483, 483, 483, 699, 483, 699, 483, 699, 483, 699, 483, 9, 483, 699, 483, 699, 699, 699, 483, 9, 9, 699, 699, 699, 699, 699, 699, 9, 699, 699] ++ tail) = some tail from by
      intro tail
      rfl) suffix9737
  | decide +kernel

theorem ok_root_3_1_8_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.r.r T3_3.l.l T4_1.r.l T5_8.r.l suffix9737 = some suffix9737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.r.r T3_3.l.l T4_1.r.l T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9737
  | decide +kernel

theorem ok_root_3_1_8_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.r.r T3_3.l.l T4_1.r.l T5_8.r.r suffix9737 = some suffix9738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.r.r T3_3.l.l T4_1.r.l T5_8.r.r ([989563230964247702] ++ tail) = some tail from by
      intro tail
      rfl) suffix9738
  | decide +kernel

theorem ok_root_3_1_8_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.r.r T3_3.l.l T4_1.r.r T5_8.r.l suffix9738 = some suffix9739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.r.r T3_3.l.l T4_1.r.r T5_8.r.l ([7479943704656570] ++ tail) = some tail from by
      intro tail
      rfl) suffix9739
  | decide +kernel

theorem ok_root_3_1_8_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.r.r T3_3.l.l T4_1.r.r T5_8.r.r suffix9739 = some suffix9740 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.r.r T3_3.l.l T4_1.r.r T5_8.r.r ([340886726747765902] ++ tail) = some tail from by
      intro tail
      rfl) suffix9740
  | decide +kernel

theorem ok_root_3_1_8_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.r.r T3_3.l.r T4_1.r.l T5_8.r.l suffix9740 = some suffix9740 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.r.r T2_10.r.r T3_3.l.r T4_1.r.l T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9740
  | decide +kernel

theorem ok_root_3_1_8_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.r.r T3_3.l.r T4_1.r.l T5_8.r.r suffix9740 = some suffix9741 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.r.r T2_10.r.r T3_3.l.r T4_1.r.l T5_8.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix9741
  | decide +kernel

theorem ok_root_3_1_8_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.r.r T3_3.l.r T4_1.r.r T5_8.r.l suffix9741 = some suffix9742 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.r.r T2_10.r.r T3_3.l.r T4_1.r.r T5_8.r.l ([340948664471255698] ++ tail) = some tail from by
      intro tail
      rfl) suffix9742
  | decide +kernel

theorem ok_root_3_1_8_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.r.r T3_3.l.r T4_1.r.r T5_8.r.r suffix9742 = some suffix9743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_10.r.r.v).add T3_3.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.r.r T2_10.r.r T3_3.l.r T4_1.r.r T5_8.r.r ([998421034076842874] ++ tail) = some tail from by
      intro tail
      rfl) suffix9743
  | decide +kernel

theorem ok_root_3_1_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_3.l.v).add T4_1.r.v).add T5_8.r.v) T1_9.r T2_10.r T3_3.l T4_1.r T5_8.r suffix9417 = some suffix9743 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.r T2_10.r T3_3.l T4_1.r T5_8.r suffix9418 = some suffix9743
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9673)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9615)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9518)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9452)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9419)
            · exact ok_root_3_1_8_b27_b0
            · exact ok_root_3_1_8_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9485)
            · exact ok_root_3_1_8_b27_b2
            · exact ok_root_3_1_8_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9551)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9519)
            · exact ok_root_3_1_8_b27_b4
            · exact ok_root_3_1_8_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9582)
            · exact ok_root_3_1_8_b27_b6
            · exact ok_root_3_1_8_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9643)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9617)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9616)
            · exact ok_root_3_1_8_b27_b8
            · exact ok_root_3_1_8_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9618)
            · exact ok_root_3_1_8_b27_b10
            · exact ok_root_3_1_8_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9645)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9644)
            · exact ok_root_3_1_8_b27_b12
            · exact ok_root_3_1_8_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9646)
            · exact ok_root_3_1_8_b27_b14
            · exact ok_root_3_1_8_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9737)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9702)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9675)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9674)
            · exact ok_root_3_1_8_b27_b16
            · exact ok_root_3_1_8_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9676)
            · exact ok_root_3_1_8_b27_b18
            · exact ok_root_3_1_8_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9704)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9703)
            · exact ok_root_3_1_8_b27_b20
            · exact ok_root_3_1_8_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9705)
            · exact ok_root_3_1_8_b27_b22
            · exact ok_root_3_1_8_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9740)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9738)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9737)
            · exact ok_root_3_1_8_b27_b24
            · exact ok_root_3_1_8_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9739)
            · exact ok_root_3_1_8_b27_b26
            · exact ok_root_3_1_8_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9741)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9740)
            · exact ok_root_3_1_8_b27_b28
            · exact ok_root_3_1_8_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9742)
            · exact ok_root_3_1_8_b27_b30
            · exact ok_root_3_1_8_b27_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_10
