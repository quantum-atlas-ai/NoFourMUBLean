import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_07.Part006

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_9_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_9.r.v) T1_6.r T2_7.l T3_4.l T4_9.r T5_9.r suffix8685 = some suffix8694 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_9.r.v) T1_6.r T2_7.l T3_4.l T4_9.r T5_9.r ([0, 3056840519753691142, 3020667171151626246, 3636551152817345682, 4140954311041200590, 3137759902436295334, 3372136199210623046, 3483516726240392954, 3843778308042085786] ++ tail) = some tail from by
      intro tail
      rfl) suffix8694
  | decide +kernel

theorem ok_root_4_9_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_9.l.v) T1_6.r T2_7.l T3_4.r T4_9.l T5_9.l suffix8694 = some suffix8852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_9.l.v) T1_6.r T2_7.l T3_4.r T4_9.l T5_9.l ([0, 3171783188963204246, 0, 1047, 1047, 1047, 1047, 231, 1047, 231, 231, 1047, 231, 231, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 251, 1047, 1047, 1047, 251, 1047, 3761684371270466266, 3589418518920364030, 747708038407781762, 0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 251, 1047, 231, 231, 1047, 1047, 231, 231, 231, 231, 231, 231, 1047, 1167, 231, 231, 3886681250944794078, 2918374246250786814, 3127125424705875126, 0, 1047, 1167, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 251, 1047, 1047, 1047, 251, 1047, 1167, 1167, 1167, 13, 4562318088082325486, 13, 1167, 1167, 251, 1167, 1167, 1167, 251, 1167, 3608905031600962394, 3562897967854739454, 1171824316102451102, 3270844788721560878, 0, 251, 1047, 251, 251, 1047, 1167, 251, 1047, 251, 1167, 251, 231, 251, 1167, 251, 251, 1167, 1167, 251, 1167, 1167, 1167, 251, 1167, 251, 1167, 251, 251, 1167, 1167, 251, 251, 0, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 2792862013715034110, 2954877654411120638, 3625526210637897726] ++ tail) = some tail from by
      intro tail
      rfl) suffix8852
  | decide +kernel

theorem ok_root_4_9_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_9.r.v) T1_6.r T2_7.l T3_4.r T4_9.l T5_9.r suffix8852 = some suffix8853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_9.r.v) T1_6.r T2_7.l T3_4.r T4_9.l T5_9.r ([3536130556610726990] ++ tail) = some tail from by
      intro tail
      rfl) suffix8853
  | decide +kernel

theorem ok_root_4_9_9_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.r.l T5_9.l.l suffix8854 = some suffix8885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.r.l T5_9.l.l ([0, 1047, 1047, 1047, 1047, 1047, 1047, 231, 231, 231, 231, 231, 231, 231, 231, 251, 1047, 251, 1047, 1047, 1047, 1047, 4607415983609265566, 231, 231, 231, 231, 251, 1047, 251, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix8885
  | decide +kernel

theorem ok_root_4_9_9_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.r.l T5_9.l.r suffix8885 = some suffix8886 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.r.l T5_9.l.r ([4310784875725322946] ++ tail) = some tail from by
      intro tail
      rfl) suffix8886
  | decide +kernel

theorem ok_root_4_9_9_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.r.r T5_9.l.l suffix8886 = some suffix8916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.r.r T5_9.l.l ([0, 4607855814332201658, 4608110566399908234, 4607856020389935746, 4608110729533143386, 4184078490329898478, 4085096253119380894, 231, 231, 1055, 231, 231, 231, 3796795911950220838, 4265020138320338366, 1251, 4608119293706312226, 4607855951569754954, 4608101873218271754, 4139139208129699366, 4607389784157740470, 9, 251, 231, 251, 4607873380756830914, 251, 4337068674272296534, 251, 4220089643623235062] ++ tail) = some tail from by
      intro tail
      rfl) suffix8916
  | decide +kernel

theorem ok_root_4_9_9_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.r.r T5_9.l.r suffix8916 = some suffix8917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.r.r T5_9.l.r ([4607882219992422906] ++ tail) = some tail from by
      intro tail
      rfl) suffix8917
  | decide +kernel

theorem ok_root_4_9_9_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.r.l T5_9.l.l suffix8917 = some suffix8918 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.r.l T5_9.l.l ([3751557450918215542] ++ tail) = some tail from by
      intro tail
      rfl) suffix8918
  | decide +kernel

theorem ok_root_4_9_9_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.r.l T5_9.l.r suffix8918 = some suffix8918 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.r.l T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8918
  | decide +kernel

theorem ok_root_4_9_9_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.r.r T5_9.l.l suffix8918 = some suffix8919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.r.r T5_9.l.l ([3643849772897340878] ++ tail) = some tail from by
      intro tail
      rfl) suffix8919
  | decide +kernel

theorem ok_root_4_9_9_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.r.r T5_9.l.r suffix8919 = some suffix8919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.r.r T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8919
  | decide +kernel

theorem ok_root_4_9_9_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.r.l T5_9.l.l suffix8919 = some suffix8952 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.r.l T5_9.l.l ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix8952
  | decide +kernel

theorem ok_root_4_9_9_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.r.l T5_9.l.r suffix8952 = some suffix8980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.r.l T5_9.l.r ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix8980
  | decide +kernel

theorem ok_root_4_9_9_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.r.r T5_9.l.l suffix8980 = some suffix9013 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.r.r T5_9.l.l ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix9013
  | decide +kernel

theorem ok_root_4_9_9_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.r.r T5_9.l.r suffix9013 = some suffix9044 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.r.r T5_9.l.r ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix9044
  | decide +kernel

theorem ok_root_4_9_9_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.r.l T5_9.l.l suffix9044 = some suffix9045 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.r.l T5_9.l.l ([3143519463734529942] ++ tail) = some tail from by
      intro tail
      rfl) suffix9045
  | decide +kernel

theorem ok_root_4_9_9_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.r.l T5_9.l.r suffix9045 = some suffix9046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.r.l T5_9.l.r ([3544339186677960270] ++ tail) = some tail from by
      intro tail
      rfl) suffix9046
  | decide +kernel

theorem ok_root_4_9_9_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.r.r T5_9.l.l suffix9046 = some suffix9047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.r.r T5_9.l.l ([3332723785083858670] ++ tail) = some tail from by
      intro tail
      rfl) suffix9047
  | decide +kernel

theorem ok_root_4_9_9_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.r.r T5_9.l.r suffix9047 = some suffix9048 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.r.r T5_9.l.r ([3670440345275928054] ++ tail) = some tail from by
      intro tail
      rfl) suffix9048
  | decide +kernel

theorem ok_root_4_9_9_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.r.l T5_9.l.l suffix9048 = some suffix9081 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.r.l T5_9.l.l ([0, 251, 1047, 251, 4428124756452760186, 1047, 4607521244793593294, 251, 4607486266412129782, 251, 251, 251, 251, 251, 1047, 251, 251, 1167, 1167, 251, 4365140332358761178, 4355302468301176670, 4607600315107925534, 4184289179950554854, 4607556549206597198, 251, 1167, 251, 251, 251, 1167, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix9081
  | decide +kernel

theorem ok_root_4_9_9_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.r.l T5_9.l.r suffix9081 = some suffix9082 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.r.l T5_9.l.r ([4031997105533156250] ++ tail) = some tail from by
      intro tail
      rfl) suffix9082
  | decide +kernel

theorem ok_root_4_9_9_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.r.r T5_9.l.l suffix9082 = some suffix9113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.r.r T5_9.l.l ([0, 251, 4608136817105738418, 4607873466345675778, 4608101813004810922, 4094208713432596054, 4580447291067571718, 9, 251, 251, 251, 4607899674471078754, 251, 251, 251, 4184166339590938150, 4607943525910920374, 4554146380913539890, 4607899785804553398, 4608110557465918290, 4049278227325419142, 4517511228313722430, 9, 251, 251, 251, 4607943577559620610, 251, 251, 251, 4148243035558641230] ++ tail) = some tail from by
      intro tail
      rfl) suffix9113
  | decide +kernel

theorem ok_root_4_9_9_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.r.r T5_9.l.r suffix9113 = some suffix9114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.r.r T5_9.l.r ([4608128098187664346] ++ tail) = some tail from by
      intro tail
      rfl) suffix9114
  | decide +kernel

theorem ok_root_4_9_9_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.r.l T5_9.l.l suffix9114 = some suffix9115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.r.l T5_9.l.l ([3787955305903603710] ++ tail) = some tail from by
      intro tail
      rfl) suffix9115
  | decide +kernel

theorem ok_root_4_9_9_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.r.l T5_9.l.r suffix9115 = some suffix9116 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.r.l T5_9.l.r ([4454152850166513662] ++ tail) = some tail from by
      intro tail
      rfl) suffix9116
  | decide +kernel

theorem ok_root_4_9_9_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.r.r T5_9.l.l suffix9116 = some suffix9117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.r.r T5_9.l.l ([3662136541052735070] ++ tail) = some tail from by
      intro tail
      rfl) suffix9117
  | decide +kernel

theorem ok_root_4_9_9_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.r.r T5_9.l.r suffix9117 = some suffix9118 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.r.r T5_9.l.r ([4256241482865032894] ++ tail) = some tail from by
      intro tail
      rfl) suffix9118
  | decide +kernel

theorem ok_root_4_9_9_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.r.l T5_9.l.l suffix9118 = some suffix9151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.r.l T5_9.l.l ([0, 251, 231, 231, 231, 251, 251, 251, 231, 231, 231, 231, 231, 231, 231, 231, 231, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix9151
  | decide +kernel

theorem ok_root_4_9_9_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.r.l T5_9.l.r suffix9151 = some suffix9184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.r.l T5_9.l.r ([0, 1167, 1167, 231, 1167, 1167, 1167, 231, 1167, 231, 231, 231, 231, 231, 231, 231, 231, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 251, 1167, 1167, 1167, 251, 1167] ++ tail) = some tail from by
      intro tail
      rfl) suffix9184
  | decide +kernel

theorem ok_root_4_9_9_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.r.r T5_9.l.l suffix9184 = some suffix9217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.r.r T5_9.l.l ([0, 251, 231, 251, 251, 251, 231, 251, 251, 231, 231, 231, 231, 231, 231, 231, 231, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix9217
  | decide +kernel

theorem ok_root_4_9_9_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.r.r T5_9.l.r suffix9217 = some suffix9250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.r.r T5_9.l.r ([0, 231, 1167, 4607846812131121962, 4581062425704323602, 231, 4607266415668239846, 4301039903023103598, 4607266561588059614, 231, 231, 231, 231, 231, 231, 231, 231, 1167, 1167, 4607917069164157874, 4491095986289842802, 251, 1167, 4283148563916545678, 4607363215515287054, 251, 1167, 251, 775, 231, 1167, 251, 1167] ++ tail) = some tail from by
      intro tail
      rfl) suffix9250
  | decide +kernel

theorem ok_root_4_9_9_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.r.l T5_9.l.l suffix9250 = some suffix9251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.r.l T5_9.l.l ([3188950897680551934] ++ tail) = some tail from by
      intro tail
      rfl) suffix9251
  | decide +kernel

theorem ok_root_4_9_9_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.r.l T5_9.l.r suffix9251 = some suffix9252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.r.l T5_9.l.r ([3814554674433900542] ++ tail) = some tail from by
      intro tail
      rfl) suffix9252
  | decide +kernel

theorem ok_root_4_9_9_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.r.r T5_9.l.l suffix9252 = some suffix9253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.r.r T5_9.l.l ([3378093680704925574] ++ tail) = some tail from by
      intro tail
      rfl) suffix9253
  | decide +kernel

theorem ok_root_4_9_9_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.r.r T5_9.l.r suffix9253 = some suffix9254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.r.r T5_9.l.r ([3940655927479185310] ++ tail) = some tail from by
      intro tail
      rfl) suffix9254
  | decide +kernel

theorem ok_root_4_9_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_9.l.v) T1_6.r T2_7.l T3_4.r T4_9.r T5_9.l suffix8853 = some suffix9254 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_7.l T3_4.r T4_9.r T5_9.l suffix8854 = some suffix9254
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9048)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8919)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8917)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8886)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8885)
            · exact ok_root_4_9_9_b22_b0
            · exact ok_root_4_9_9_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8916)
            · exact ok_root_4_9_9_b22_b2
            · exact ok_root_4_9_9_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8918)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8918)
            · exact ok_root_4_9_9_b22_b4
            · exact ok_root_4_9_9_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8919)
            · exact ok_root_4_9_9_b22_b6
            · exact ok_root_4_9_9_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9044)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8980)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8952)
            · exact ok_root_4_9_9_b22_b8
            · exact ok_root_4_9_9_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9013)
            · exact ok_root_4_9_9_b22_b10
            · exact ok_root_4_9_9_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9046)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9045)
            · exact ok_root_4_9_9_b22_b12
            · exact ok_root_4_9_9_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9047)
            · exact ok_root_4_9_9_b22_b14
            · exact ok_root_4_9_9_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9118)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9114)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9082)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9081)
            · exact ok_root_4_9_9_b22_b16
            · exact ok_root_4_9_9_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9113)
            · exact ok_root_4_9_9_b22_b18
            · exact ok_root_4_9_9_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9116)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9115)
            · exact ok_root_4_9_9_b22_b20
            · exact ok_root_4_9_9_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9117)
            · exact ok_root_4_9_9_b22_b22
            · exact ok_root_4_9_9_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9250)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9184)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9151)
            · exact ok_root_4_9_9_b22_b24
            · exact ok_root_4_9_9_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9217)
            · exact ok_root_4_9_9_b22_b26
            · exact ok_root_4_9_9_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9252)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9251)
            · exact ok_root_4_9_9_b22_b28
            · exact ok_root_4_9_9_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9253)
            · exact ok_root_4_9_9_b22_b30
            · exact ok_root_4_9_9_b22_b31

theorem ok_root_4_9_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_9.r.v) T1_6.r T2_7.l T3_4.r T4_9.r T5_9.r suffix9254 = some suffix9261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_9.r.v) T1_6.r T2_7.l T3_4.r T4_9.r T5_9.r ([0, 4517150014228642706, 4607293036638861906, 4085622486802496518, 4607679523498597398, 4084770106934296310, 4156828125838368422] ++ tail) = some tail from by
      intro tail
      rfl) suffix9261
  | decide +kernel

theorem ok_root_4_9_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_9.l.v) T1_6.r T2_7.r T3_4.l T4_9.l T5_9.l suffix9261 = some suffix9500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_9.l.v) T1_6.r T2_7.r T3_4.l T4_9.l T5_9.l ([0, 1116502226338923222, 0, 775, 775, 231, 1167, 231, 231, 231, 231, 1167, 775, 775, 1167, 1167, 1167, 775, 9, 9, 1167, 1167, 0, 231, 2615875205337849862, 775, 1167, 1167, 2706008521478684678, 9, 286137533075590166, 2388596659915196946, 0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 1167, 1167, 231, 231, 231, 231, 231, 231, 1167, 1167, 231, 231, 1167, 1167, 231, 231, 0, 231, 231, 231, 231, 231, 231, 231, 231, 1167, 231, 1167, 1167, 231, 231, 1167, 231, 1167, 1167, 231, 231, 593936746594276158, 9, 0, 231, 231, 231, 231, 8179816222217922, 1424331508924582118, 231, 231, 0, 9, 231, 1355280391993787698, 2318320275049088378, 0, 1167, 1167, 1167, 775, 1167, 1167, 1167, 1167, 1319552306941919294, 9, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1337566671125119134, 1733830163433988102, 1167, 1167, 1167, 1167, 0, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 9, 1167, 1167, 1079078311777783438, 0, 0, 1167, 1167, 251, 1167, 1167, 1167, 251, 231, 1167, 1167, 1167, 1167, 1167, 1167, 251, 1167, 1167, 1167, 251, 1167, 1167, 1167, 251, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 251, 1167, 0, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 765169971629446554, 0, 268036852328669182, 0, 1167, 1167, 1167, 1167, 1167, 1167, 519686368054591078, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 0, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167] ++ tail) = some tail from by
      intro tail
      rfl) suffix9500
  | decide +kernel

theorem ok_root_4_9_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_9.r.v) T1_6.r T2_7.r T3_4.l T4_9.l T5_9.r suffix9500 = some suffix9506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_9.r.v) T1_6.r T2_7.r T3_4.l T4_9.l T5_9.r ([0, 2723705917394558982, 3343078305551456082, 2831559108512523206, 2936875195071686762, 3251770556707532798] ++ tail) = some tail from by
      intro tail
      rfl) suffix9506
  | decide +kernel

theorem ok_root_4_9_9_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.l T3_4.l.l T4_9.r.l T5_9.l.l suffix9507 = some suffix9540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.l T3_4.l.l T4_9.r.l T5_9.l.l ([0, 775, 775, 775, 775, 231, 231, 231, 231, 775, 775, 775, 775, 231, 231, 231, 231, 775, 775, 775, 775, 231, 231, 231, 231, 775, 775, 775, 775, 775, 775, 775, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix9540
  | decide +kernel

theorem ok_root_4_9_9_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.l T3_4.l.l T4_9.r.l T5_9.l.r suffix9540 = some suffix9570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.l T3_4.l.l T4_9.r.l T5_9.l.r ([0, 775, 775, 775, 775, 231, 775, 231, 231, 775, 775, 231, 775, 231, 775, 775, 775, 775, 775, 775, 775, 231, 775, 775, 775, 775, 775, 775, 775, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix9570
  | decide +kernel

theorem ok_root_4_9_9_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.l T3_4.l.l T4_9.r.r T5_9.l.l suffix9570 = some suffix9603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.l T3_4.l.l T4_9.r.r T5_9.l.l ([0, 775, 775, 775, 775, 231, 231, 775, 231, 775, 775, 775, 775, 231, 231, 775, 775, 775, 775, 775, 775, 775, 231, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix9603
  | decide +kernel

theorem ok_root_4_9_9_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.l T3_4.l.l T4_9.r.r T5_9.l.r suffix9603 = some suffix9636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.l T3_4.l.l T4_9.r.r T5_9.l.r ([0, 775, 775, 775, 775, 231, 775, 775, 775, 775, 775, 775, 775, 231, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix9636
  | decide +kernel

theorem ok_root_4_9_9_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.l T3_4.l.r T4_9.r.l T5_9.l.l suffix9636 = some suffix9669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.l T3_4.l.r T4_9.r.l T5_9.l.l ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix9669
  | decide +kernel

theorem ok_root_4_9_9_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.l T3_4.l.r T4_9.r.l T5_9.l.r suffix9669 = some suffix9702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.l T3_4.l.r T4_9.r.l T5_9.l.r ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix9702
  | decide +kernel

theorem ok_root_4_9_9_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.l T3_4.l.r T4_9.r.r T5_9.l.l suffix9702 = some suffix9735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.l T3_4.l.r T4_9.r.r T5_9.l.l ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix9735
  | decide +kernel

theorem ok_root_4_9_9_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.l T3_4.l.r T4_9.r.r T5_9.l.r suffix9735 = some suffix9768 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.l T3_4.l.r T4_9.r.r T5_9.l.r ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix9768
  | decide +kernel

theorem ok_root_4_9_9_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.r T3_4.l.l T4_9.r.l T5_9.l.l suffix9768 = some suffix9785 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.r T3_4.l.l T4_9.r.l T5_9.l.l ([0, 775, 775, 432344331559866678, 775, 775, 231, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix9785
  | decide +kernel

theorem ok_root_4_9_9_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.r T3_4.l.l T4_9.r.l T5_9.l.r suffix9785 = some suffix9793 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.r T3_4.l.l T4_9.r.l T5_9.l.r ([0, 775, 775, 775, 775, 775, 775, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix9793
  | decide +kernel

theorem ok_root_4_9_9_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.r T3_4.l.l T4_9.r.r T5_9.l.l suffix9793 = some suffix9819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.r T3_4.l.l T4_9.r.r T5_9.l.l ([0, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix9819
  | decide +kernel

theorem ok_root_4_9_9_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.r T3_4.l.l T4_9.r.r T5_9.l.r suffix9819 = some suffix9846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.r T3_4.l.l T4_9.r.r T5_9.l.r ([0, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix9846
  | decide +kernel

theorem ok_root_4_9_9_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.r T3_4.l.r T4_9.r.l T5_9.l.l suffix9846 = some suffix9875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.r T3_4.l.r T4_9.r.l T5_9.l.l ([0, 231, 231, 231, 231, 231, 231, 231, 231, 124891265803228986, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 205920668481493042, 277907868114491346, 322979108738832354, 775, 466030200686410814, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix9875
  | decide +kernel

theorem ok_root_4_9_9_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.r T3_4.l.r T4_9.r.l T5_9.l.r suffix9875 = some suffix9901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.r T3_4.l.r T4_9.r.l T5_9.l.r ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 775, 231, 231, 231, 231, 231, 231, 9, 775, 775, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix9901
  | decide +kernel

theorem ok_root_4_9_9_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.r T3_4.l.r T4_9.r.r T5_9.l.l suffix9901 = some suffix9934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.r T3_4.l.r T4_9.r.r T5_9.l.l ([0, 231, 231, 231, 231, 231, 231, 231, 231, 277987299172554458, 231, 775, 775, 231, 231, 231, 231, 231, 231, 775, 231, 231, 231, 231, 231, 775, 775, 775, 775, 231, 231, 775, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix9934
  | decide +kernel

theorem ok_root_4_9_9_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.r T3_4.l.r T4_9.r.r T5_9.l.r suffix9934 = some suffix9967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.r T3_4.l.r T4_9.r.r T5_9.l.r ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 775, 775, 775, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 775, 775, 775, 775, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix9967
  | decide +kernel

theorem ok_root_4_9_9_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.l T3_4.l.l T4_9.r.l T5_9.l.l suffix9967 = some suffix10000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.l T3_4.l.l T4_9.r.l T5_9.l.l ([0, 775, 775, 775, 775, 775, 775, 251, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix10000
  | decide +kernel

theorem ok_root_4_9_9_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.l T3_4.l.l T4_9.r.l T5_9.l.r suffix10000 = some suffix10033 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.l T3_4.l.l T4_9.r.l T5_9.l.r ([0, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix10033
  | decide +kernel

theorem ok_root_4_9_9_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.l T3_4.l.l T4_9.r.r T5_9.l.l suffix10033 = some suffix10066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.l T3_4.l.l T4_9.r.r T5_9.l.l ([0, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix10066
  | decide +kernel

theorem ok_root_4_9_9_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.l T3_4.l.l T4_9.r.r T5_9.l.r suffix10066 = some suffix10099 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.l T3_4.l.l T4_9.r.r T5_9.l.r ([0, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix10099
  | decide +kernel

theorem ok_root_4_9_9_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.l T3_4.l.r T4_9.r.l T5_9.l.l suffix10099 = some suffix10132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.l T3_4.l.r T4_9.r.l T5_9.l.l ([0, 251, 231, 231, 231, 231, 231, 231, 231, 251, 775, 251, 231, 231, 231, 231, 231, 251, 775, 251, 251, 251, 251, 251, 251, 251, 775, 251, 775, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix10132
  | decide +kernel

theorem ok_root_4_9_9_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.l T3_4.l.r T4_9.r.l T5_9.l.r suffix10132 = some suffix10165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.l T3_4.l.r T4_9.r.l T5_9.l.r ([0, 775, 775, 231, 775, 231, 231, 231, 231, 775, 775, 231, 775, 231, 231, 231, 231, 775, 775, 775, 775, 1167, 1167, 775, 775, 775, 775, 775, 775, 1167, 1167, 775, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix10165
  | decide +kernel

theorem ok_root_4_9_9_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.l T3_4.l.r T4_9.r.r T5_9.l.l suffix10165 = some suffix10198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.l T3_4.l.r T4_9.r.r T5_9.l.l ([0, 251, 231, 251, 775, 231, 231, 231, 231, 251, 231, 251, 775, 231, 231, 231, 231, 251, 251, 251, 775, 251, 251, 251, 251, 251, 775, 251, 775, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix10198
  | decide +kernel

theorem ok_root_4_9_9_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.l T3_4.l.r T4_9.r.r T5_9.l.r suffix10198 = some suffix10231 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.l T3_4.l.r T4_9.r.r T5_9.l.r ([0, 231, 775, 775, 775, 231, 231, 231, 231, 231, 775, 775, 775, 231, 231, 231, 231, 775, 775, 775, 775, 251, 775, 775, 775, 775, 775, 775, 775, 231, 775, 775, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix10231
  | decide +kernel

theorem ok_root_4_9_9_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.r T3_4.l.l T4_9.r.l T5_9.l.l suffix10231 = some suffix10252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.r T3_4.l.l T4_9.r.l T5_9.l.l ([0, 775, 775, 775, 775, 775, 775, 775, 775, 9, 775, 775, 775, 775, 775, 495368303695368990, 775, 775, 775, 775, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix10252
  | decide +kernel

theorem ok_root_4_9_9_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.r T3_4.l.l T4_9.r.l T5_9.l.r suffix10252 = some suffix10271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.r T3_4.l.l T4_9.r.l T5_9.l.r ([0, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 9, 775, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix10271
  | decide +kernel

theorem ok_root_4_9_9_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.r T3_4.l.l T4_9.r.r T5_9.l.l suffix10271 = some suffix10272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.r T3_4.l.l T4_9.r.r T5_9.l.l ([1454221487543161406] ++ tail) = some tail from by
      intro tail
      rfl) suffix10272
  | decide +kernel

theorem ok_root_4_9_9_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.r T3_4.l.l T4_9.r.r T5_9.l.r suffix10272 = some suffix10300 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.r T3_4.l.l T4_9.r.r T5_9.l.r ([0, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix10300
  | decide +kernel

theorem ok_root_4_9_9_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.r T3_4.l.r T4_9.r.l T5_9.l.l suffix10300 = some suffix10333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.r T3_4.l.r T4_9.r.l T5_9.l.l ([0, 1167, 775, 775, 775, 251, 231, 231, 231, 377013319153752218, 476030861070833778, 775, 775, 448094967030725790, 663836740427111870, 592201358946491462, 775, 1167, 775, 775, 775, 251, 1167, 251, 251, 512103578291149034, 638151479688960218, 611156416136222890, 775, 484220443780193478, 1167, 583290882388663430, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix10333
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_07
