import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell07_10.Part006

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_9_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.l.v).add T4_9.r.v).add T5_1.r.v) T1_7.r T2_10.r T3_7.l T4_9.r T5_1.r suffix8828 = some suffix8829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.l.v).add T4_9.r.v).add T5_1.r.v) T1_7.r T2_10.r T3_7.l T4_9.r T5_1.r ([2440959277273320026] ++ tail) = some tail from by
      intro tail
      rfl) suffix8829
  | decide +kernel

theorem ok_root_7_9_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.r.v).add T4_9.l.v).add T5_1.l.v) T1_7.r T2_10.r T3_7.r T4_9.l T5_1.l suffix8829 = some suffix8982 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.r.v).add T4_9.l.v).add T5_1.l.v) T1_7.r T2_10.r T3_7.r T4_9.l T5_1.l ([0, 0, 135, 135, 135, 135, 1187, 1329219890679136254, 1187, 135, 0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 4500741970171271498, 135, 135, 135, 135, 135, 135, 1058353028578381022, 0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 0, 0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 0, 135, 135, 135, 135, 135, 135, 2055824985984867782, 0, 523, 523, 910465025037295614, 523, 523, 523, 1005673346866315262, 135, 523, 523, 2748056325224609538, 523, 523, 523, 1201861077315739646, 523, 523, 523, 4248241981173536826, 523, 523, 1519026130370867198, 135, 523, 523, 5435057192930774, 447373687679663734, 1489994043752087550, 0, 523, 523, 1373366774163443534, 135, 523, 523, 1, 135, 523, 523, 1193266924152524638, 523, 523, 523, 523, 523, 523, 135, 523, 135, 523, 523, 523, 107020372613214206, 0, 135, 135, 135, 135, 512907399676284366, 945243824213478790, 135, 1697713925552594942, 3735482301648215062, 3617091752021728606, 3219050132469194638, 1, 3335084525049879370, 2983206083939539938, 2939801039982829054, 2345291134026129310] ++ tail) = some tail from by
      intro tail
      rfl) suffix8982
  | decide +kernel

theorem ok_root_7_9_1_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.r.l T2_10.r.l T3_7.r.l T4_9.l.l T5_1.r.l suffix8983 = some suffix9016 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.r.l T2_10.r.l T3_7.r.l T4_9.l.l T5_1.r.l ([0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 523, 135, 135, 135, 135, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix9016
  | decide +kernel

theorem ok_root_7_9_1_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.r.l T2_10.r.l T3_7.r.l T4_9.l.l T5_1.r.r suffix9016 = some suffix9044 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.r.l T2_10.r.l T3_7.r.l T4_9.l.l T5_1.r.r ([0, 135, 963, 135, 963, 135, 963, 135, 135, 523, 963, 135, 135, 523, 135, 963, 963, 135, 135, 963, 135, 135, 523, 5, 523, 963, 135, 963] ++ tail) = some tail from by
      intro tail
      rfl) suffix9044
  | decide +kernel

theorem ok_root_7_9_1_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.r.l T2_10.r.l T3_7.r.l T4_9.l.r T5_1.r.l suffix9044 = some suffix9068 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.r.l T2_10.r.l T3_7.r.l T4_9.l.r T5_1.r.l ([0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix9068
  | decide +kernel

theorem ok_root_7_9_1_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.r.l T2_10.r.l T3_7.r.l T4_9.l.r T5_1.r.r suffix9068 = some suffix9069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.r.l T2_10.r.l T3_7.r.l T4_9.l.r T5_1.r.r ([2695180073140738930] ++ tail) = some tail from by
      intro tail
      rfl) suffix9069
  | decide +kernel

theorem ok_root_7_9_1_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.r.l T2_10.r.l T3_7.r.r T4_9.l.l T5_1.r.l suffix9069 = some suffix9102 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.r.l T2_10.r.l T3_7.r.r T4_9.l.l T5_1.r.l ([0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix9102
  | decide +kernel

theorem ok_root_7_9_1_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.r.l T2_10.r.l T3_7.r.r T4_9.l.l T5_1.r.r suffix9102 = some suffix9135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.r.l T2_10.r.l T3_7.r.r T4_9.l.l T5_1.r.r ([0, 135, 963, 135, 135, 135, 963, 135, 135, 135, 523, 135, 135, 135, 523, 135, 135, 135, 963, 135, 135, 135, 963, 135, 135, 135, 523, 135, 135, 135, 963, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix9135
  | decide +kernel

theorem ok_root_7_9_1_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.r.l T2_10.r.l T3_7.r.r T4_9.l.r T5_1.r.l suffix9135 = some suffix9164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.r.l T2_10.r.l T3_7.r.r T4_9.l.r T5_1.r.l ([0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix9164
  | decide +kernel

theorem ok_root_7_9_1_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.r.l T2_10.r.l T3_7.r.r T4_9.l.r T5_1.r.r suffix9164 = some suffix9165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.r.l T2_10.r.l T3_7.r.r T4_9.l.r T5_1.r.r ([1964844867310731002] ++ tail) = some tail from by
      intro tail
      rfl) suffix9165
  | decide +kernel

theorem ok_root_7_9_1_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.r.l T2_10.r.r T3_7.r.l T4_9.l.l T5_1.r.l suffix9165 = some suffix9190 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.r.l T2_10.r.r T3_7.r.l T4_9.l.l T5_1.r.l ([0, 523, 523, 523, 523, 523, 523, 135, 135, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 135, 135, 523, 523] ++ tail) = some tail from by
      intro tail
      rfl) suffix9190
  | decide +kernel

theorem ok_root_7_9_1_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.r.l T2_10.r.r T3_7.r.l T4_9.l.l T5_1.r.r suffix9190 = some suffix9191 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.r.l T2_10.r.r T3_7.r.l T4_9.l.l T5_1.r.r ([2307971365392619750] ++ tail) = some tail from by
      intro tail
      rfl) suffix9191
  | decide +kernel

theorem ok_root_7_9_1_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.r.l T2_10.r.r T3_7.r.l T4_9.l.r T5_1.r.l suffix9191 = some suffix9192 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.r.l T2_10.r.r T3_7.r.l T4_9.l.r T5_1.r.l ([1623578320668990450] ++ tail) = some tail from by
      intro tail
      rfl) suffix9192
  | decide +kernel

theorem ok_root_7_9_1_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.r.l T2_10.r.r T3_7.r.l T4_9.l.r T5_1.r.r suffix9192 = some suffix9193 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.r.l T2_10.r.r T3_7.r.l T4_9.l.r T5_1.r.r ([2290489193954024058] ++ tail) = some tail from by
      intro tail
      rfl) suffix9193
  | decide +kernel

theorem ok_root_7_9_1_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.r.l T2_10.r.r T3_7.r.r T4_9.l.l T5_1.r.l suffix9193 = some suffix9226 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.r.l T2_10.r.r T3_7.r.r T4_9.l.l T5_1.r.l ([0, 135, 523, 135, 135, 523, 523, 135, 135, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 135, 135, 523, 523, 135, 135, 523, 523, 523, 523, 523, 523, 523, 523] ++ tail) = some tail from by
      intro tail
      rfl) suffix9226
  | decide +kernel

theorem ok_root_7_9_1_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.r.l T2_10.r.r T3_7.r.r T4_9.l.l T5_1.r.r suffix9226 = some suffix9227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.r.l T2_10.r.r T3_7.r.r T4_9.l.l T5_1.r.r ([2427016449219370550] ++ tail) = some tail from by
      intro tail
      rfl) suffix9227
  | decide +kernel

theorem ok_root_7_9_1_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.r.l T2_10.r.r T3_7.r.r T4_9.l.r T5_1.r.l suffix9227 = some suffix9258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.r.l T2_10.r.r T3_7.r.r T4_9.l.r T5_1.r.l ([0, 135, 135, 135, 135, 135, 135, 135, 135, 523, 523, 8214490108177470, 89279377814580238, 1017257489325854054, 523, 557785074865925302, 135, 135, 135, 135, 135, 135, 135, 135, 135, 1814842854745948126, 523, 135, 1634505269706067590, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix9258
  | decide +kernel

theorem ok_root_7_9_1_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.r.l T2_10.r.r T3_7.r.r T4_9.l.r T5_1.r.r suffix9258 = some suffix9259 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.r.l T2_10.r.r T3_7.r.r T4_9.l.r T5_1.r.r ([1661123497026125230] ++ tail) = some tail from by
      intro tail
      rfl) suffix9259
  | decide +kernel

theorem ok_root_7_9_1_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.r.r T2_10.r.l T3_7.r.l T4_9.l.l T5_1.r.l suffix9259 = some suffix9260 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.r.r T2_10.r.l T3_7.r.l T4_9.l.l T5_1.r.l ([3699735425846352706] ++ tail) = some tail from by
      intro tail
      rfl) suffix9260
  | decide +kernel

theorem ok_root_7_9_1_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.r.r T2_10.r.l T3_7.r.l T4_9.l.l T5_1.r.r suffix9260 = some suffix9261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.r.r T2_10.r.l T3_7.r.l T4_9.l.l T5_1.r.r ([3672907668235754138] ++ tail) = some tail from by
      intro tail
      rfl) suffix9261
  | decide +kernel

theorem ok_root_7_9_1_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.r.r T2_10.r.l T3_7.r.l T4_9.l.r T5_1.r.l suffix9261 = some suffix9262 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.r.r T2_10.r.l T3_7.r.l T4_9.l.r T5_1.r.l ([3653855494444948474] ++ tail) = some tail from by
      intro tail
      rfl) suffix9262
  | decide +kernel

theorem ok_root_7_9_1_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.r.r T2_10.r.l T3_7.r.l T4_9.l.r T5_1.r.r suffix9262 = some suffix9263 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.r.r T2_10.r.l T3_7.r.l T4_9.l.r T5_1.r.r ([3690350801693186810] ++ tail) = some tail from by
      intro tail
      rfl) suffix9263
  | decide +kernel

theorem ok_root_7_9_1_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.r.r T2_10.r.l T3_7.r.r T4_9.l.l T5_1.r.l suffix9263 = some suffix9264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.r.r T2_10.r.l T3_7.r.r T4_9.l.l T5_1.r.l ([3237100230474210950] ++ tail) = some tail from by
      intro tail
      rfl) suffix9264
  | decide +kernel

theorem ok_root_7_9_1_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.r.r T2_10.r.l T3_7.r.r T4_9.l.l T5_1.r.r suffix9264 = some suffix9265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.r.r T2_10.r.l T3_7.r.r T4_9.l.l T5_1.r.r ([3255141412198423990] ++ tail) = some tail from by
      intro tail
      rfl) suffix9265
  | decide +kernel

theorem ok_root_7_9_1_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.r.r T2_10.r.l T3_7.r.r T4_9.l.r T5_1.r.l suffix9265 = some suffix9270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.r.r T2_10.r.l T3_7.r.r T4_9.l.r T5_1.r.l ([0, 135, 135, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix9270
  | decide +kernel

theorem ok_root_7_9_1_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.r.r T2_10.r.l T3_7.r.r T4_9.l.r T5_1.r.r suffix9270 = some suffix9271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.r.r T2_10.r.l T3_7.r.r T4_9.l.r T5_1.r.r ([3029970672928431950] ++ tail) = some tail from by
      intro tail
      rfl) suffix9271
  | decide +kernel

theorem ok_root_7_9_1_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.r.r T2_10.r.r T3_7.r.l T4_9.l.l T5_1.r.l suffix9271 = some suffix9272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.r.r T2_10.r.r T3_7.r.l T4_9.l.l T5_1.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix9272
  | decide +kernel

theorem ok_root_7_9_1_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.r.r T2_10.r.r T3_7.r.l T4_9.l.l T5_1.r.r suffix9272 = some suffix9273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.r.r T2_10.r.r T3_7.r.l T4_9.l.l T5_1.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix9273
  | decide +kernel

theorem ok_root_7_9_1_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.r.r T2_10.r.r T3_7.r.l T4_9.l.r T5_1.r.l suffix9273 = some suffix9274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.r.r T2_10.r.r T3_7.r.l T4_9.l.r T5_1.r.l ([3136654183940233978] ++ tail) = some tail from by
      intro tail
      rfl) suffix9274
  | decide +kernel

theorem ok_root_7_9_1_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.r.r T2_10.r.r T3_7.r.l T4_9.l.r T5_1.r.r suffix9274 = some suffix9275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.r.r T2_10.r.r T3_7.r.l T4_9.l.r T5_1.r.r ([3253976669911784010] ++ tail) = some tail from by
      intro tail
      rfl) suffix9275
  | decide +kernel

theorem ok_root_7_9_1_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.r.r T2_10.r.r T3_7.r.r T4_9.l.l T5_1.r.l suffix9275 = some suffix9276 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.l.v) T1_7.r.r T2_10.r.r T3_7.r.r T4_9.l.l T5_1.r.l ([3002851786760396094] ++ tail) = some tail from by
      intro tail
      rfl) suffix9276
  | decide +kernel

theorem ok_root_7_9_1_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.r.r T2_10.r.r T3_7.r.r T4_9.l.l T5_1.r.r suffix9276 = some suffix9277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.l.v).add T5_1.r.r.v) T1_7.r.r T2_10.r.r T3_7.r.r T4_9.l.l T5_1.r.r ([3056877664846486678] ++ tail) = some tail from by
      intro tail
      rfl) suffix9277
  | decide +kernel

theorem ok_root_7_9_1_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.r.r T2_10.r.r T3_7.r.r T4_9.l.r T5_1.r.l suffix9277 = some suffix9278 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.l.v) T1_7.r.r T2_10.r.r T3_7.r.r T4_9.l.r T5_1.r.l ([2579531425933958774] ++ tail) = some tail from by
      intro tail
      rfl) suffix9278
  | decide +kernel

theorem ok_root_7_9_1_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.r.r T2_10.r.r T3_7.r.r T4_9.l.r T5_1.r.r suffix9278 = some suffix9279 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_9.l.r.v).add T5_1.r.r.v) T1_7.r.r T2_10.r.r T3_7.r.r T4_9.l.r T5_1.r.r ([2759693260736699782] ++ tail) = some tail from by
      intro tail
      rfl) suffix9279
  | decide +kernel

theorem ok_root_7_9_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.r.v).add T4_9.l.v).add T5_1.r.v) T1_7.r T2_10.r T3_7.r T4_9.l T5_1.r suffix8982 = some suffix9279 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.r T2_10.r T3_7.r T4_9.l T5_1.r suffix8983 = some suffix9279
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9259)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9165)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9069)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9044)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9016)
            · exact ok_root_7_9_1_b29_b0
            · exact ok_root_7_9_1_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9068)
            · exact ok_root_7_9_1_b29_b2
            · exact ok_root_7_9_1_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9135)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9102)
            · exact ok_root_7_9_1_b29_b4
            · exact ok_root_7_9_1_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9164)
            · exact ok_root_7_9_1_b29_b6
            · exact ok_root_7_9_1_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9193)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9191)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9190)
            · exact ok_root_7_9_1_b29_b8
            · exact ok_root_7_9_1_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9192)
            · exact ok_root_7_9_1_b29_b10
            · exact ok_root_7_9_1_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9227)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9226)
            · exact ok_root_7_9_1_b29_b12
            · exact ok_root_7_9_1_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9258)
            · exact ok_root_7_9_1_b29_b14
            · exact ok_root_7_9_1_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9271)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9263)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9261)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9260)
            · exact ok_root_7_9_1_b29_b16
            · exact ok_root_7_9_1_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9262)
            · exact ok_root_7_9_1_b29_b18
            · exact ok_root_7_9_1_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9265)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9264)
            · exact ok_root_7_9_1_b29_b20
            · exact ok_root_7_9_1_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9270)
            · exact ok_root_7_9_1_b29_b22
            · exact ok_root_7_9_1_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9275)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9273)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9272)
            · exact ok_root_7_9_1_b29_b24
            · exact ok_root_7_9_1_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9274)
            · exact ok_root_7_9_1_b29_b26
            · exact ok_root_7_9_1_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9277)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9276)
            · exact ok_root_7_9_1_b29_b28
            · exact ok_root_7_9_1_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9278)
            · exact ok_root_7_9_1_b29_b30
            · exact ok_root_7_9_1_b29_b31

theorem ok_root_7_9_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.r.v).add T4_9.r.v).add T5_1.l.v) T1_7.r T2_10.r T3_7.r T4_9.r T5_1.l suffix9279 = some suffix9284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.r.v).add T4_9.r.v).add T5_1.l.v) T1_7.r T2_10.r T3_7.r T4_9.r T5_1.l ([0, 815159648669256282, 7260122814787414, 5409432601127562, 7532879594655118] ++ tail) = some tail from by
      intro tail
      rfl) suffix9284
  | decide +kernel

theorem ok_root_7_9_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.r.v).add T4_9.r.v).add T5_1.r.v) T1_7.r T2_10.r T3_7.r T4_9.r T5_1.r suffix9284 = some suffix9300 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.r.v).add T4_9.r.v).add T5_1.r.v) T1_7.r T2_10.r T3_7.r T4_9.r T5_1.r ([0, 1085736943890983498, 1730600512817801610, 791159188114976230, 1381201056504859798, 690532882507770330, 1362044215446817066, 53031150915628654, 881658151950634222, 3796885769050659794, 2173464515449847806, 2479982260666498782, 2694277547885075346, 3001080959731767930, 1750680699658280958, 2156229262384832326] ++ tail) = some tail from by
      intro tail
      rfl) suffix9300
  | decide +kernel

theorem ok_root_7_9_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_10.v).add T3_7.v).add T4_9.v).add T5_1.v) T1_7 T2_10 T3_7 T4_9 T5_1 suffix7119 = some suffix9300 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_10 T3_7 T4_9 T5_1 suffix7120 = some suffix9300
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8561)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7838)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7295)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7294)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7233)
            · exact ok_root_7_9_1_b0
            · exact ok_root_7_9_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7295)
            · exact ok_root_7_9_1_b2
            · exact ok_root_7_9_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7836)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7532)
            · exact ok_root_7_9_1_b4
            · exact ok_root_7_9_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7837)
            · exact ok_root_7_9_1_b6
            · exact ok_root_7_9_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7957)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7955)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7923)
            · exact ok_root_7_9_1_b8
            · exact ok_root_7_9_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7956)
            · exact ok_root_7_9_1_b10
            · exact ok_root_7_9_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8553)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8267)
            · exact ok_root_7_9_1_b12
            · exact ok_root_7_9_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8554)
            · exact ok_root_7_9_1_b14
            · exact ok_root_7_9_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8811)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8581)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8580)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8573)
            · exact ok_root_7_9_1_b16
            · exact ok_root_7_9_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8580)
            · exact ok_root_7_9_1_b18
            · exact ok_root_7_9_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8809)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8628)
            · exact ok_root_7_9_1_b20
            · exact ok_root_7_9_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8810)
            · exact ok_root_7_9_1_b22
            · exact ok_root_7_9_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8829)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8827)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8818)
            · exact ok_root_7_9_1_b24
            · exact ok_root_7_9_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8828)
            · exact ok_root_7_9_1_b26
            · exact ok_root_7_9_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9279)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8982)
            · exact ok_root_7_9_1_b28
            · exact ok_root_7_9_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9284)
            · exact ok_root_7_9_1_b30
            · exact ok_root_7_9_1_b31

theorem ok_root_7_9_2 : run_root_7_9 T5_2 suffix9300 = some suffix9352 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_2 ([0, 0, 0, 9, 2722886700188207658, 9, 2615055816735304146, 2111104759612672970, 1777640664073227114, 0, 1498677160898816858, 2480361759681616282, 1985171293381938170, 1534604837207755642, 2327428617635748146, 1859264258379873326, 1255571055483407266, 1371886732728405046, 4607401923237493130, 0, 4051193198621055978, 9, 3916384517899688754, 3388742867429956362, 2678646015892925638, 2750659741134892094, 2336069219522194486, 4060147012971010786, 3539000266760175246, 3128693648607919534, 3326237035845319618, 3064210371131165926, 3352695896100837682, 0, 3425667995144296986, 3119054999309613690, 2651888507077295390, 2777927827071745150, 2183180160584559718, 3137516732667664794, 2723063353248324002, 2634094234331782478, 2021341132831276222, 3655051831085636138, 3726696463850281562, 3282163301869427990, 3138066126240538166, 3192056691239845182, 5, 2903808637665287366, 3101576252025215986, 2542497197581475398] ++ tail) = some tail from by
      intro tail
      rfl) suffix9352
  | decide +kernel

theorem ok_root_7_9_3 : run_root_7_9 T5_3 suffix9352 = some suffix9352 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9352
  | decide +kernel

theorem ok_root_7_9_4 : run_root_7_9 T5_4 suffix9352 = some suffix9352 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9352
  | decide +kernel

theorem ok_root_7_9_5 : run_root_7_9 T5_5 suffix9352 = some suffix9352 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9352
  | decide +kernel

theorem ok_root_7_9_6 : run_root_7_9 T5_6 suffix9352 = some suffix9352 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9352
  | decide +kernel

theorem ok_root_7_9_7 : run_root_7_9 T5_7 suffix9352 = some suffix9352 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9352
  | decide +kernel

theorem ok_root_7_9_8 : run_root_7_9 T5_8 suffix9352 = some suffix9352 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9352
  | decide +kernel

theorem ok_root_7_9_9 : run_root_7_9 T5_9 suffix9352 = some suffix9352 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9352
  | decide +kernel

theorem ok_root_7_9_10 : run_root_7_9 T5_10 suffix9352 = some suffix9352 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9352
  | decide +kernel

theorem ok_root_7_9_11 : run_root_7_9 T5_11 suffix9352 = some suffix9352 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_9 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9352
  | decide +kernel

theorem ok_root_7_9 : run_root_7 T4_9 suffix7092 = some suffix9352 := by
  have h12 : allH [] run_root_7_9 suffix9352 = some suffix9352 := rfl
  have h11 := prepend (f := run_root_7_9) ok_root_7_9_11 h12
  have h10 := prepend (f := run_root_7_9) ok_root_7_9_10 h11
  have h9 := prepend (f := run_root_7_9) ok_root_7_9_9 h10
  have h8 := prepend (f := run_root_7_9) ok_root_7_9_8 h9
  have h7 := prepend (f := run_root_7_9) ok_root_7_9_7 h8
  have h6 := prepend (f := run_root_7_9) ok_root_7_9_6 h7
  have h5 := prepend (f := run_root_7_9) ok_root_7_9_5 h6
  have h4 := prepend (f := run_root_7_9) ok_root_7_9_4 h5
  have h3 := prepend (f := run_root_7_9) ok_root_7_9_3 h4
  have h2 := prepend (f := run_root_7_9) ok_root_7_9_2 h3
  have h1 := prepend (f := run_root_7_9) ok_root_7_9_1 h2
  have h0 := prepend (f := run_root_7_9) ok_root_7_9_0 h1
  exact h0

theorem ok_root_7_10 : run_root_7 T4_10 suffix9352 = some suffix9356 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_10 ([0, 0, 1225278162781236846, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9356
  | decide +kernel

theorem ok_root_7_11 : run_root_7 T4_11 suffix9356 = some suffix9358 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_11 ([2350887154578033338, 2251807696462711862] ++ tail) = some tail from by
      intro tail
      rfl) suffix9358
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix121 = some suffix9358 := by
  have h12 : allH [] run_root_7 suffix9358 = some suffix9358 := rfl
  have h11 := prepend (f := run_root_7) ok_root_7_11 h12
  have h10 := prepend (f := run_root_7) ok_root_7_10 h11
  have h9 := prepend (f := run_root_7) ok_root_7_9 h10
  have h8 := prepend (f := run_root_7) ok_root_7_8 h9
  have h7 := prepend (f := run_root_7) ok_root_7_7 h8
  have h6 := prepend (f := run_root_7) ok_root_7_6 h7
  have h5 := prepend (f := run_root_7) ok_root_7_5 h6
  have h4 := prepend (f := run_root_7) ok_root_7_4 h5
  have h3 := prepend (f := run_root_7) ok_root_7_3 h4
  have h2 := prepend (f := run_root_7) ok_root_7_2 h3
  have h1 := prepend (f := run_root_7) ok_root_7_1 h2
  have h0 := prepend (f := run_root_7) ok_root_7_0 h1
  exact h0

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_10.v).add T3_8.v).add v.v) T1_7 T2_10 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix9358 = some suffix9358 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9358
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix9358 = some suffix9360 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([0, 2289784843759971242] ++ tail) = some tail from by
      intro tail
      rfl) suffix9360
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix9360 = some suffix9443 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([0, 3137968458686662818, 0, 2190784870450469974, 0, 0, 2388715395894475830, 1577627658526523222, 2046045544200695550, 1569086653069311438, 0, 1541563677194207062, 143, 1388907483426692462, 143, 1397422100889591758, 143, 1235758707850567174, 143, 1123124736391085750, 143, 988403776191061310, 143, 1802459919275929598, 2198644340985294846, 1586511712763903918, 2036664554495332350, 1281463206585744886, 2604100669657702398, 0, 9, 9, 0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 9, 1776902646957174134, 0, 2461379638237075666, 5, 0, 599, 143, 599, 599, 143, 599, 143, 5, 143, 143, 599, 599, 599, 5, 2613675037642726870, 0, 0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 4611063535945999982, 4354741177262544302, 1651646704065190818, 3397221716987862726] ++ tail) = some tail from by
      intro tail
      rfl) suffix9443
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix9443 = some suffix9446 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([0, 0, 3336008449732384554] ++ tail) = some tail from by
      intro tail
      rfl) suffix9446
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix9446 = some suffix9448 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([4186002403083997190, 3825441628840006970] ++ tail) = some tail from by
      intro tail
      rfl) suffix9448
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix9448 = some suffix9450 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([0, 3712144165778233826] ++ tail) = some tail from by
      intro tail
      rfl) suffix9450
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix9450 = some suffix9450 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9450
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix9450 = some suffix9452 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9452
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix9452 = some suffix9597 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([0, 2435145582925573058, 1174713864704176126, 2048209849100913838, 188725447161376766, 0, 2760702478479962030, 0, 2408833894025956726, 9, 2363877157078519246, 2399800641499368766, 2778410014460636822, 2778542058934861574, 2733339332030750270, 0, 1895476003826699862, 2012420438513954174, 1471909438651805086, 1696992886335229174, 1742432944541912718, 1904404536460176838, 1255824772086967766, 1525935385591344438, 1931338224833891686, 1706044126184516854, 2426997319310708374, 2057438739522407878, 2292223165429215230, 2337039813411294950, 1751466420406537966, 1922445228759428622, 0, 2102387127053135086, 9, 1850045042360511622, 9, 9, 2021392796993768758, 2111394566825839814, 1715007525362683078, 1859061226686663790, 2003308021150305558, 9, 9, 9, 2426839410543062470, 2435741331559427374, 2138407042079730982, 9, 2372910658712948246, 2408825372810579334, 2039424710379867502, 2129408913795706102, 2210658029904801190, 9, 2012359132150680862, 9, 2255254582305049654, 2355379311374622598, 0, 2336934827230477862, 2399879900825599390, 2796688510508449670, 0, 1571366682064686806, 1787381435151650318, 1017213319882206750, 1345861898089614718, 1850291109626514862, 1579969819386424630, 1355273219406802742, 1661351143178317414, 693042296620256894, 1134263238966111694, 2175164995788140542, 2274103913866026814, 1562429774244638518, 1787442939083271766, 1841363015079415222, 2202152010383040430, 1328357140398985110, 1634426259487567542, 0, 1940398475524320638, 2066420237692390678, 1579961229451693318, 1751036511360019630, 1940284091955481950, 2012271420328406302, 1715007525362633974, 9, 1859395366551776726, 2021454721831808358, 1417893344366415182, 1643011821803154678, 2336996331162082934, 2399932617254125030, 1940451191952870846, 2066464175207787846, 2165666099995389430, 1931338405222346086, 2012332941439946022, 2310071610679885542, 2400038290629148238, 1841468894612688406, 2003510666296618398, 1850317686883937710, 1949326613021060470, 2084197176050248918, 2787047198331990014, 0, 2534899258702016054, 9, 2877673855496331158, 2823446380101123758, 2481014495926906510, 2507904452943498718, 9, 3048634959993970534, 0, 2868745550806007806, 2373279682302607334, 2301275071081603070, 0, 2895811545386942438, 2877665600568770358, 2436136958176280310, 2490048495777226310, 2219788348691820070, 2255720586256002502, 2409282632207974262, 2490215758983184070, 3075841018290061310, 3075797432802484118, 5, 0, 2705746692595223530, 2471282615430728634, 9, 2273375203944844430, 2219173369504877686, 2741573256783875326, 2669947049260113494, 2984534832255199618] ++ tail) = some tail from by
      intro tail
      rfl) suffix9597
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix9597 = some suffix9729 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([0, 7496652422532254, 0, 0, 1399632423324748942, 791804863433821526, 1161020945350225094, 1751000794412395822, 1543949698201488750, 1192510881060351222, 0, 9, 1417664602998664294, 9, 1904052976207473838, 9, 1733013067649608934, 1886065189315177606, 1453658164105964670, 9, 9, 9, 1894408721633725454, 9, 0, 422606648581156262, 890884287163968782, 539682870044806502, 981237230701866614, 1327882623822663094, 863871442543111486, 603067026736271070, 1071291974660328974, 431666847732075934, 0, 1201553530974932134, 1435687960809770070, 791655819478658126, 1097847791811791878, 1489766125961981086, 9, 944918884167691502, 1237591295885421718, 21, 1561981963774684462, 1751054077776243910, 1183547894198750398, 1435679147536895070, 1706061847219449078, 9, 9, 1372927699656969598, 1598028593497607446, 863906867433139470, 1174584890157280414, 1561990751277755710, 1697028431484169478, 1426751027219934374, 7506465436994854, 944501529310522670, 1867910268065672302, 0, 2030522651924532886, 0, 2264446130145906054, 9, 2147493388991573454, 2237468830674128190, 1859043385392565566, 2003088333573196990, 9, 1, 2724041887476276854, 2462543121487318462, 2353591054002588854, 0, 1868560362905054958, 1390941694439697982, 1679576493301182302, 1071371070777880238, 0, 2021542270445276710, 2147537695873895830, 1643029087571824006, 1832101227343195398, 1976435879657885062, 2048405650204503358, 1859131475171708102, 1904607173016501902, 2066631378284207606, 1400010818532593134, 1652106947628215646, 1877435964361911766, 1976427315492867470, 1571077055240105302, 1715104359695093014, 2679401483459854310, 2706256307644014326, 1, 2363675173356314150, 1, 2634488838780690430, 2715474776373075822, 2102862167614775174, 2264842452546969254, 2075576790139710934, 620048739307286526, 0, 1291563847791947014, 1552702317564701830, 899944434775223654, 1237626471667485910, 2066173964267744646, 1571147509883080406, 1841240479661919734, 2129224487899909366, 0, 2317940446033906594, 1957916642102389854, 1678500071418367046, 9, 2606109206584413302, 9, 2596803043246427158, 9, 2381312181679144318, 2552356617132498150, 2200838437585775870, 2452969570664983670, 2264187478625070254, 2209968447135779894, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9729
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix9729 = some suffix9733 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([0, 1542820658673315262, 0, 2191461853964119190] ++ tail) = some tail from by
      intro tail
      rfl) suffix9733
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix9733 = some suffix9733 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9733
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix9358 = some suffix9733 := by
  have h12 : allH [] run_root_8 suffix9733 = some suffix9733 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_10.v).add T3_9.v).add v.v) T1_7 T2_10 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix9733 = some suffix9733 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9733
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix9733 = some suffix9738 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([0, 0, 1226583642598477822, 2128015007930805318, 1281293524753346558] ++ tail) = some tail from by
      intro tail
      rfl) suffix9738
  | decide +kernel

noncomputable def run_root_9_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_10.v).add T3_9.v).add T4_2.v).add v.v) T1_7 T2_10 T3_9 T4_2 v

theorem ok_root_9_2_0 : run_root_9_2 T5_0 suffix9738 = some suffix9809 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_0 ([0, 0, 9, 3073847942738099486, 2245433100201790766, 0, 3682466755872709082, 3137311299666631314, 3101519998052223026, 2615299964152859298, 2372399175354621222, 2589046423977257250, 3645646310531775934, 3416340962789337794, 2749721600020147646, 3173894249698119174, 0, 2866690701401644398, 2686520328694340830, 1948344229448302494, 1777198089857253374, 3289457594509762382, 2452141080065232614, 2299035688264232958, 2597605021041736870, 0, 2875988172602264290, 13, 2894196085711595818, 13, 13, 2120034345362091462, 2561167206494018522, 2354357866513033802, 2651327160839473530, 2038688077784550734, 2407860101826239426, 2264008797278644962, 13, 3235853929743932662, 3137065009745136370, 3010682744992509054, 13, 2623725448834494462, 2732224827877739846, 2434556243557044174, 2713814604868369742, 2542897722187762910, 13, 2642390329808767842, 9, 2237652912973065334, 1381766364396170950, 0, 755994723501912062, 999795360708627654, 683707929318559742, 819457226348523062, 1669271535336361982, 1615988407863734270, 1462079092431327230, 1453673605792526334, 2219795285065956718, 3200679306240183654, 0, 3474430360990461190, 13, 3172962147523579902, 2803289124120506366, 2920760285631795038, 2273461056181252094] ++ tail) = some tail from by
      intro tail
      rfl) suffix9809
  | decide +kernel

theorem ok_root_9_2_1 : run_root_9_2 T5_1 suffix9809 = some suffix9810 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_1 ([2741633626846136762] ++ tail) = some tail from by
      intro tail
      rfl) suffix9810
  | decide +kernel

theorem ok_root_9_2_2 : run_root_9_2 T5_2 suffix9810 = some suffix9811 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_2 ([2732385282357876442] ++ tail) = some tail from by
      intro tail
      rfl) suffix9811
  | decide +kernel

theorem ok_root_9_2_3 : run_root_9_2 T5_3 suffix9811 = some suffix9811 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9811
  | decide +kernel

theorem ok_root_9_2_4 : run_root_9_2 T5_4 suffix9811 = some suffix9811 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9811
  | decide +kernel

theorem ok_root_9_2_5 : run_root_9_2 T5_5 suffix9811 = some suffix9811 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9811
  | decide +kernel

theorem ok_root_9_2_6 : run_root_9_2 T5_6 suffix9811 = some suffix9811 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9811
  | decide +kernel

theorem ok_root_9_2_7 : run_root_9_2 T5_7 suffix9811 = some suffix9811 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9811
  | decide +kernel

theorem ok_root_9_2_8 : run_root_9_2 T5_8 suffix9811 = some suffix9811 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9811
  | decide +kernel

theorem ok_root_9_2_9 : run_root_9_2 T5_9 suffix9811 = some suffix9811 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9811
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_10
