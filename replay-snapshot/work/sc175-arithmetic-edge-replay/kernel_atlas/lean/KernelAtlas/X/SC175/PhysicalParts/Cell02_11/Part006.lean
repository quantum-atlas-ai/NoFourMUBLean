import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_11.Part005

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_5_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_1.l.v) T1_2.l T2_11.r T3_4.r T4_5.r T5_1.l suffix7704 = some suffix7833 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_1.l.v) T1_2.l T2_11.r T3_4.r T4_5.r T5_1.l ([0, 4482753690074241794, 4486611232131733726, 9, 2174566753999198034, 0, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 419, 419, 419, 419, 419, 419, 607, 419, 419, 419, 607, 419, 419, 419, 607, 607, 0, 607, 419, 419, 9, 607, 419, 607, 607, 0, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 379, 379, 379, 379, 607, 607, 607, 607, 607, 607, 379, 379, 607, 607, 607, 607, 0, 607, 607, 607, 607, 379, 9, 379, 379, 607, 607, 9, 607, 607, 379, 9, 607, 607, 9, 2841522780760728642, 2715448740250878606, 9, 2121042278850631642, 9, 0, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 0, 607, 607, 607, 9, 607, 607, 607, 607, 607, 2319193099017188350, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7833
  | decide +kernel

theorem ok_root_4_5_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_1.r.v) T1_2.l T2_11.r T3_4.r T4_5.r T5_1.r suffix7833 = some suffix7836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_1.r.v) T1_2.l T2_11.r T3_4.r T4_5.r T5_1.r ([0, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7836
  | decide +kernel

theorem ok_root_4_5_1_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.l.l T5_1.l.l suffix7837 = some suffix7838 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.l.l T5_1.l.l ([3599042435310689534] ++ tail) = some tail from by
      intro tail
      rfl) suffix7838
  | decide +kernel

theorem ok_root_4_5_1_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.l.l T5_1.l.r suffix7838 = some suffix7839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.l.l T5_1.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7839
  | decide +kernel

theorem ok_root_4_5_1_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.l.r T5_1.l.l suffix7839 = some suffix7840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.l.r T5_1.l.l ([3544454122751139190] ++ tail) = some tail from by
      intro tail
      rfl) suffix7840
  | decide +kernel

theorem ok_root_4_5_1_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.l.r T5_1.l.r suffix7840 = some suffix7841 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.l.r T5_1.l.r ([3616916620187802630] ++ tail) = some tail from by
      intro tail
      rfl) suffix7841
  | decide +kernel

theorem ok_root_4_5_1_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.l.l T5_1.l.l suffix7841 = some suffix7842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.l.l T5_1.l.l ([3906479260012911266] ++ tail) = some tail from by
      intro tail
      rfl) suffix7842
  | decide +kernel

theorem ok_root_4_5_1_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.l.l T5_1.l.r suffix7842 = some suffix7843 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.l.l T5_1.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7843
  | decide +kernel

theorem ok_root_4_5_1_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.l.r T5_1.l.l suffix7843 = some suffix7876 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.l.r T5_1.l.l ([0, 419, 419, 291, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 291, 419, 419, 419, 291, 419, 419, 419, 291, 419, 419, 419, 291, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix7876
  | decide +kernel

theorem ok_root_4_5_1_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.l.r T5_1.l.r suffix7876 = some suffix7877 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.l.r T5_1.l.r ([3843200810972354978] ++ tail) = some tail from by
      intro tail
      rfl) suffix7877
  | decide +kernel

theorem ok_root_4_5_1_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.l.l T5_1.l.l suffix7877 = some suffix7878 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.l.l T5_1.l.l ([3481393849912336382] ++ tail) = some tail from by
      intro tail
      rfl) suffix7878
  | decide +kernel

theorem ok_root_4_5_1_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.l.l T5_1.l.r suffix7878 = some suffix7879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.l.l T5_1.l.r ([3625940827676614014] ++ tail) = some tail from by
      intro tail
      rfl) suffix7879
  | decide +kernel

theorem ok_root_4_5_1_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.l.r T5_1.l.l suffix7879 = some suffix7912 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.l.r T5_1.l.l ([0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix7912
  | decide +kernel

theorem ok_root_4_5_1_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.l.r T5_1.l.r suffix7912 = some suffix7913 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.l.r T5_1.l.r ([3553346878332501502] ++ tail) = some tail from by
      intro tail
      rfl) suffix7913
  | decide +kernel

theorem ok_root_4_5_1_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.l.l T5_1.l.l suffix7913 = some suffix7934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.l.l T5_1.l.l ([0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix7934
  | decide +kernel

theorem ok_root_4_5_1_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.l.l T5_1.l.r suffix7934 = some suffix7935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.l.l T5_1.l.r ([3951576837276048178] ++ tail) = some tail from by
      intro tail
      rfl) suffix7935
  | decide +kernel

theorem ok_root_4_5_1_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.l.r T5_1.l.l suffix7935 = some suffix7968 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.l.r T5_1.l.l ([0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix7968
  | decide +kernel

theorem ok_root_4_5_1_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.l.r T5_1.l.r suffix7968 = some suffix7991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.l.r T5_1.l.r ([0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix7991
  | decide +kernel

theorem ok_root_4_5_1_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.l.l T5_1.l.l suffix7991 = some suffix7992 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.l.l T5_1.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7992
  | decide +kernel

theorem ok_root_4_5_1_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.l.l T5_1.l.r suffix7992 = some suffix7992 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.l.l T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7992
  | decide +kernel

theorem ok_root_4_5_1_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.l.r T5_1.l.l suffix7992 = some suffix7993 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.l.r T5_1.l.l ([3360299265090919542] ++ tail) = some tail from by
      intro tail
      rfl) suffix7993
  | decide +kernel

theorem ok_root_4_5_1_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.l.r T5_1.l.r suffix7993 = some suffix7994 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.l.r T5_1.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7994
  | decide +kernel

theorem ok_root_4_5_1_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.l.l T5_1.l.l suffix7994 = some suffix7995 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.l.l T5_1.l.l ([3672529737143556578] ++ tail) = some tail from by
      intro tail
      rfl) suffix7995
  | decide +kernel

theorem ok_root_4_5_1_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.l.l T5_1.l.r suffix7995 = some suffix7996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.l.l T5_1.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7996
  | decide +kernel

theorem ok_root_4_5_1_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.l.r T5_1.l.l suffix7996 = some suffix8023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.l.r T5_1.l.l ([0, 419, 291, 419, 419, 419, 291, 419, 419, 419, 291, 419, 419, 419, 291, 419, 1087, 419, 1087, 5, 419, 419, 419, 419, 419, 419, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix8023
  | decide +kernel

theorem ok_root_4_5_1_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.l.r T5_1.l.r suffix8023 = some suffix8024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.l.r T5_1.l.r ([3654322374234347786] ++ tail) = some tail from by
      intro tail
      rfl) suffix8024
  | decide +kernel

theorem ok_root_4_5_1_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.l.l T5_1.l.l suffix8024 = some suffix8025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.l.l T5_1.l.l ([3243169606029811398] ++ tail) = some tail from by
      intro tail
      rfl) suffix8025
  | decide +kernel

theorem ok_root_4_5_1_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.l.l T5_1.l.r suffix8025 = some suffix8026 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.l.l T5_1.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix8026
  | decide +kernel

theorem ok_root_4_5_1_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.l.r T5_1.l.l suffix8026 = some suffix8058 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.l.r T5_1.l.l ([0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 1087, 2648123276106988958, 5, 419, 419, 419, 419, 419, 5, 1075, 1075, 419, 419, 419, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix8058
  | decide +kernel

theorem ok_root_4_5_1_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.l.r T5_1.l.r suffix8058 = some suffix8059 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.l.r T5_1.l.r ([3351195257306881262] ++ tail) = some tail from by
      intro tail
      rfl) suffix8059
  | decide +kernel

theorem ok_root_4_5_1_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.l.l T5_1.l.l suffix8059 = some suffix8083 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.l.l T5_1.l.l ([0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix8083
  | decide +kernel

theorem ok_root_4_5_1_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.l.l T5_1.l.r suffix8083 = some suffix8084 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.l.l T5_1.l.r ([3654550557198129746] ++ tail) = some tail from by
      intro tail
      rfl) suffix8084
  | decide +kernel

theorem ok_root_4_5_1_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.l.r T5_1.l.l suffix8084 = some suffix8117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.l.r T5_1.l.l ([0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix8117
  | decide +kernel

theorem ok_root_4_5_1_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.l.r T5_1.l.r suffix8117 = some suffix8146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.l.r T5_1.l.r ([0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix8146
  | decide +kernel

theorem ok_root_4_5_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_1.l.v) T1_2.r T2_11.l T3_4.l T4_5.l T5_1.l suffix7836 = some suffix8146 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_11.l T3_4.l T4_5.l T5_1.l suffix7837 = some suffix8146
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7991)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7877)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7841)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7839)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7838)
            · exact ok_root_4_5_1_b16_b0
            · exact ok_root_4_5_1_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7840)
            · exact ok_root_4_5_1_b16_b2
            · exact ok_root_4_5_1_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7843)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7842)
            · exact ok_root_4_5_1_b16_b4
            · exact ok_root_4_5_1_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7876)
            · exact ok_root_4_5_1_b16_b6
            · exact ok_root_4_5_1_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7913)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7879)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7878)
            · exact ok_root_4_5_1_b16_b8
            · exact ok_root_4_5_1_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7912)
            · exact ok_root_4_5_1_b16_b10
            · exact ok_root_4_5_1_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7935)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7934)
            · exact ok_root_4_5_1_b16_b12
            · exact ok_root_4_5_1_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7968)
            · exact ok_root_4_5_1_b16_b14
            · exact ok_root_4_5_1_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8024)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7994)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7992)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7992)
            · exact ok_root_4_5_1_b16_b16
            · exact ok_root_4_5_1_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7993)
            · exact ok_root_4_5_1_b16_b18
            · exact ok_root_4_5_1_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7996)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7995)
            · exact ok_root_4_5_1_b16_b20
            · exact ok_root_4_5_1_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8023)
            · exact ok_root_4_5_1_b16_b22
            · exact ok_root_4_5_1_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8059)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8026)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8025)
            · exact ok_root_4_5_1_b16_b24
            · exact ok_root_4_5_1_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8058)
            · exact ok_root_4_5_1_b16_b26
            · exact ok_root_4_5_1_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8084)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8083)
            · exact ok_root_4_5_1_b16_b28
            · exact ok_root_4_5_1_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8117)
            · exact ok_root_4_5_1_b16_b30
            · exact ok_root_4_5_1_b16_b31

theorem ok_root_4_5_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_1.r.v) T1_2.r T2_11.l T3_4.l T4_5.l T5_1.r suffix8146 = some suffix8151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_1.r.v) T1_2.r T2_11.l T3_4.l T4_5.l T5_1.r ([0, 3670748615086709918, 3942279976794987050, 5, 3681352750777506162] ++ tail) = some tail from by
      intro tail
      rfl) suffix8151
  | decide +kernel

theorem ok_root_4_5_1_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.r.l T5_1.l.l suffix8152 = some suffix8153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.r.l T5_1.l.l ([3242598821804801206] ++ tail) = some tail from by
      intro tail
      rfl) suffix8153
  | decide +kernel

theorem ok_root_4_5_1_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.r.l T5_1.l.r suffix8153 = some suffix8154 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.r.l T5_1.l.r ([3607452247589395534] ++ tail) = some tail from by
      intro tail
      rfl) suffix8154
  | decide +kernel

theorem ok_root_4_5_1_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.r.r T5_1.l.l suffix8154 = some suffix8155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.r.r T5_1.l.l ([2945361400942115786] ++ tail) = some tail from by
      intro tail
      rfl) suffix8155
  | decide +kernel

theorem ok_root_4_5_1_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.r.r T5_1.l.r suffix8155 = some suffix8156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.r.r T5_1.l.r ([3359692781303241658] ++ tail) = some tail from by
      intro tail
      rfl) suffix8156
  | decide +kernel

theorem ok_root_4_5_1_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.r.l T5_1.l.l suffix8156 = some suffix8189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.r.l T5_1.l.l ([0, 291, 3743378731947792850, 291, 379, 291, 3996420637898839922, 291, 379, 291, 379, 291, 379, 291, 419, 291, 379, 291, 3725469895094180258, 291, 291, 291, 3969478204963428170, 291, 291, 291, 379, 291, 291, 291, 419, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix8189
  | decide +kernel

theorem ok_root_4_5_1_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.r.l T5_1.l.r suffix8189 = some suffix8190 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.r.l T5_1.l.r ([3887964450526861602] ++ tail) = some tail from by
      intro tail
      rfl) suffix8190
  | decide +kernel

theorem ok_root_4_5_1_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.r.r T5_1.l.l suffix8190 = some suffix8223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.r.r T5_1.l.l ([0, 291, 379, 291, 379, 291, 379, 291, 379, 291, 379, 291, 379, 291, 291, 291, 379, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix8223
  | decide +kernel

theorem ok_root_4_5_1_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.r.r T5_1.l.r suffix8223 = some suffix8224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.r.r T5_1.l.r ([3950667837789444170] ++ tail) = some tail from by
      intro tail
      rfl) suffix8224
  | decide +kernel

theorem ok_root_4_5_1_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.r.l T5_1.l.l suffix8224 = some suffix8257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.r.l T5_1.l.l ([0, 379, 379, 379, 379, 379, 379, 291, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 291, 379, 291, 379, 379, 379, 379, 379, 379, 379, 379, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix8257
  | decide +kernel

theorem ok_root_4_5_1_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.r.l T5_1.l.r suffix8257 = some suffix8287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.r.l T5_1.l.r ([0, 1075, 379, 379, 3490297058999573466, 379, 379, 1075, 1075, 379, 1075, 419, 1075, 379, 379, 1075, 379, 1075, 419, 3571361955362913242, 379, 379, 1075, 1075, 379, 1075, 419, 1075, 379, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix8287
  | decide +kernel

theorem ok_root_4_5_1_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.r.r T5_1.l.l suffix8287 = some suffix8320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.r.r T5_1.l.l ([0, 379, 379, 379, 379, 291, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 291, 379, 291, 379, 379, 379, 379, 379, 291, 379, 379, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix8320
  | decide +kernel

theorem ok_root_4_5_1_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.r.r T5_1.l.r suffix8320 = some suffix8348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.r.r T5_1.l.r ([0, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix8348
  | decide +kernel

theorem ok_root_4_5_1_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.r.l T5_1.l.l suffix8348 = some suffix8381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.r.l T5_1.l.l ([0, 291, 379, 291, 379, 291, 419, 291, 379, 379, 379, 379, 379, 419, 419, 291, 379, 291, 379, 291, 291, 291, 419, 291, 291, 379, 379, 291, 379, 291, 419, 291, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix8381
  | decide +kernel

theorem ok_root_4_5_1_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.r.l T5_1.l.r suffix8381 = some suffix8414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.r.l T5_1.l.r ([0, 419, 3806191499293497890, 379, 379, 419, 419, 379, 4095323899334498170, 419, 419, 379, 379, 419, 419, 379, 419, 419, 419, 379, 379, 419, 419, 379, 419, 419, 419, 379, 379, 419, 419, 379, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix8414
  | decide +kernel

theorem ok_root_4_5_1_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.r.r T5_1.l.l suffix8414 = some suffix8447 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.r.r T5_1.l.l ([0, 291, 379, 291, 379, 291, 379, 291, 379, 291, 379, 379, 379, 291, 379, 291, 379, 291, 291, 291, 291, 291, 291, 291, 291, 291, 379, 291, 379, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix8447
  | decide +kernel

theorem ok_root_4_5_1_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.r.r T5_1.l.r suffix8447 = some suffix8480 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.r.r T5_1.l.r ([0, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix8480
  | decide +kernel

theorem ok_root_4_5_1_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.r.l T5_1.l.l suffix8480 = some suffix8481 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.r.l T5_1.l.l ([3251685452268182710] ++ tail) = some tail from by
      intro tail
      rfl) suffix8481
  | decide +kernel

theorem ok_root_4_5_1_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.r.l T5_1.l.r suffix8481 = some suffix8482 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.r.l T5_1.l.r ([3450345307257183082] ++ tail) = some tail from by
      intro tail
      rfl) suffix8482
  | decide +kernel

theorem ok_root_4_5_1_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.r.r T5_1.l.l suffix8482 = some suffix8483 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.r.r T5_1.l.l ([2909332921859406778] ++ tail) = some tail from by
      intro tail
      rfl) suffix8483
  | decide +kernel

theorem ok_root_4_5_1_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.r.r T5_1.l.r suffix8483 = some suffix8484 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.r.r T5_1.l.r ([3413885780999805818] ++ tail) = some tail from by
      intro tail
      rfl) suffix8484
  | decide +kernel

theorem ok_root_4_5_1_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.r.l T5_1.l.l suffix8484 = some suffix8517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.r.l T5_1.l.l ([0, 291, 5, 291, 291, 291, 3942535772036405026, 291, 291, 291, 419, 291, 291, 291, 291, 291, 291, 291, 5, 291, 291, 291, 5, 291, 291, 291, 419, 291, 291, 291, 419, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix8517
  | decide +kernel

theorem ok_root_4_5_1_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.r.l T5_1.l.r suffix8517 = some suffix8518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.r.l T5_1.l.r ([3681177159772149858] ++ tail) = some tail from by
      intro tail
      rfl) suffix8518
  | decide +kernel

theorem ok_root_4_5_1_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.r.r T5_1.l.l suffix8518 = some suffix8550 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.r.r T5_1.l.l ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix8550
  | decide +kernel

theorem ok_root_4_5_1_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.r.r T5_1.l.r suffix8550 = some suffix8551 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.r.r T5_1.l.r ([3717004093336590154] ++ tail) = some tail from by
      intro tail
      rfl) suffix8551
  | decide +kernel

theorem ok_root_4_5_1_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.r.l T5_1.l.l suffix8551 = some suffix8584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.r.l T5_1.l.l ([0, 1075, 1075, 379, 379, 291, 419, 291, 379, 1075, 1075, 379, 379, 419, 419, 291, 379, 1191, 2891317904992214294, 1191, 1075, 419, 419, 291, 379, 1075, 1075, 1075, 1075, 419, 419, 379, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix8584
  | decide +kernel

theorem ok_root_4_5_1_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.r.l T5_1.l.r suffix8584 = some suffix8585 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.r.l T5_1.l.r ([3251606175778610510] ++ tail) = some tail from by
      intro tail
      rfl) suffix8585
  | decide +kernel

theorem ok_root_4_5_1_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.r.r T5_1.l.l suffix8585 = some suffix8618 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.r.r T5_1.l.l ([0, 379, 379, 379, 379, 291, 379, 291, 379, 379, 379, 379, 379, 291, 379, 291, 379, 379, 379, 379, 379, 291, 379, 291, 379, 379, 379, 379, 379, 291, 379, 291, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix8618
  | decide +kernel

theorem ok_root_4_5_1_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.r.r T5_1.l.r suffix8618 = some suffix8619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.r.r T5_1.l.r ([2927347174306446422] ++ tail) = some tail from by
      intro tail
      rfl) suffix8619
  | decide +kernel

theorem ok_root_4_5_1_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.r.l T5_1.l.l suffix8619 = some suffix8652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.r.l T5_1.l.l ([0, 291, 419, 291, 291, 291, 419, 291, 291, 291, 419, 291, 379, 291, 419, 291, 291, 291, 419, 291, 291, 291, 419, 291, 291, 419, 419, 291, 379, 291, 419, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix8652
  | decide +kernel

theorem ok_root_4_5_1_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.r.l T5_1.l.r suffix8652 = some suffix8685 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.r.l T5_1.l.r ([0, 419, 419, 379, 3752333111820556714, 419, 419, 379, 419, 419, 419, 379, 379, 419, 419, 379, 419, 419, 419, 419, 5, 419, 419, 419, 419, 419, 419, 379, 419, 419, 419, 419, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix8685
  | decide +kernel

theorem ok_root_4_5_1_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.r.r T5_1.l.l suffix8685 = some suffix8718 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.r.r T5_1.l.l ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix8718
  | decide +kernel

theorem ok_root_4_5_1_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.r.r T5_1.l.r suffix8718 = some suffix8751 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.r.r T5_1.l.r ([0, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 291, 379, 379, 379, 379, 379, 379, 379, 379, 379] ++ tail) = some tail from by
      intro tail
      rfl) suffix8751
  | decide +kernel

theorem ok_root_4_5_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_1.l.v) T1_2.r T2_11.l T3_4.l T4_5.r T5_1.l suffix8151 = some suffix8751 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_11.l T3_4.l T4_5.r T5_1.l suffix8152 = some suffix8751
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8480)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8224)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8156)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8154)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8153)
            · exact ok_root_4_5_1_b18_b0
            · exact ok_root_4_5_1_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8155)
            · exact ok_root_4_5_1_b18_b2
            · exact ok_root_4_5_1_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8190)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8189)
            · exact ok_root_4_5_1_b18_b4
            · exact ok_root_4_5_1_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8223)
            · exact ok_root_4_5_1_b18_b6
            · exact ok_root_4_5_1_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8348)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8287)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8257)
            · exact ok_root_4_5_1_b18_b8
            · exact ok_root_4_5_1_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8320)
            · exact ok_root_4_5_1_b18_b10
            · exact ok_root_4_5_1_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8381)
            · exact ok_root_4_5_1_b18_b12
            · exact ok_root_4_5_1_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8447)
            · exact ok_root_4_5_1_b18_b14
            · exact ok_root_4_5_1_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8551)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8484)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8482)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8481)
            · exact ok_root_4_5_1_b18_b16
            · exact ok_root_4_5_1_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8483)
            · exact ok_root_4_5_1_b18_b18
            · exact ok_root_4_5_1_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8518)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8517)
            · exact ok_root_4_5_1_b18_b20
            · exact ok_root_4_5_1_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8550)
            · exact ok_root_4_5_1_b18_b22
            · exact ok_root_4_5_1_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8619)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8585)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8584)
            · exact ok_root_4_5_1_b18_b24
            · exact ok_root_4_5_1_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8618)
            · exact ok_root_4_5_1_b18_b26
            · exact ok_root_4_5_1_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8685)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8652)
            · exact ok_root_4_5_1_b18_b28
            · exact ok_root_4_5_1_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8718)
            · exact ok_root_4_5_1_b18_b30
            · exact ok_root_4_5_1_b18_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_11
