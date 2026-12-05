import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_08.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_6 : run_root_2 T4_6 suffix442 = some suffix442 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix442
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix442 = some suffix442 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix442
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix442 = some suffix442 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix442
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix442 = some suffix442 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix442
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix442 = some suffix450 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_10 ([0, 21, 0, 21, 21, 21, 21, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix450
  | decide +kernel

noncomputable def run_root_2_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_8.v).add T3_2.v).add T4_11.v).add v.v) T1_2 T2_8 T3_2 T4_11 v

theorem ok_root_2_11_0 : run_root_2_11 T5_0 suffix450 = some suffix450 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix450
  | decide +kernel

theorem ok_root_2_11_1 : run_root_2_11 T5_1 suffix450 = some suffix450 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix450
  | decide +kernel

theorem ok_root_2_11_2 : run_root_2_11 T5_2 suffix450 = some suffix450 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix450
  | decide +kernel

theorem ok_root_2_11_3 : run_root_2_11 T5_3 suffix450 = some suffix450 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix450
  | decide +kernel

theorem ok_root_2_11_4 : run_root_2_11 T5_4 suffix450 = some suffix450 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix450
  | decide +kernel

theorem ok_root_2_11_5 : run_root_2_11 T5_5 suffix450 = some suffix450 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix450
  | decide +kernel

theorem ok_root_2_11_6 : run_root_2_11 T5_6 suffix450 = some suffix450 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix450
  | decide +kernel

theorem ok_root_2_11_7 : run_root_2_11 T5_7 suffix450 = some suffix450 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix450
  | decide +kernel

theorem ok_root_2_11_8 : run_root_2_11 T5_8 suffix450 = some suffix450 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix450
  | decide +kernel

theorem ok_root_2_11_9 : run_root_2_11 T5_9 suffix450 = some suffix454 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_9 ([0, 8054286929750434, 8230397437749322, 81061158993152066] ++ tail) = some tail from by
      intro tail
      rfl) suffix454
  | decide +kernel

theorem ok_root_2_11_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.l.v).add T4_11.l.v).add T5_10.l.v) T1_2.l T2_8.l T3_2.l T4_11.l T5_10.l suffix455 = some suffix456 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.l.v).add T4_11.l.v).add T5_10.l.v) T1_2.l T2_8.l T3_2.l T4_11.l T5_10.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix456
  | decide +kernel

theorem ok_root_2_11_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.l.v).add T4_11.l.v).add T5_10.r.v) T1_2.l T2_8.l T3_2.l T4_11.l T5_10.r suffix456 = some suffix457 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.l.v).add T4_11.l.v).add T5_10.r.v) T1_2.l T2_8.l T3_2.l T4_11.l T5_10.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix457
  | decide +kernel

theorem ok_root_2_11_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.l.v).add T4_11.r.v).add T5_10.l.v) T1_2.l T2_8.l T3_2.l T4_11.r T5_10.l suffix457 = some suffix457 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.l.v).add T4_11.r.v).add T5_10.l.v) T1_2.l T2_8.l T3_2.l T4_11.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix457
  | decide +kernel

theorem ok_root_2_11_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.l.v).add T4_11.r.v).add T5_10.r.v) T1_2.l T2_8.l T3_2.l T4_11.r T5_10.r suffix457 = some suffix458 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.l.v).add T4_11.r.v).add T5_10.r.v) T1_2.l T2_8.l T3_2.l T4_11.r T5_10.r ([7922825526414366] ++ tail) = some tail from by
      intro tail
      rfl) suffix458
  | decide +kernel

theorem ok_root_2_11_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.r.v).add T4_11.l.v).add T5_10.l.v) T1_2.l T2_8.l T3_2.r T4_11.l T5_10.l suffix458 = some suffix459 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.r.v).add T4_11.l.v).add T5_10.l.v) T1_2.l T2_8.l T3_2.r T4_11.l T5_10.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix459
  | decide +kernel

theorem ok_root_2_11_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.r.v).add T4_11.l.v).add T5_10.r.v) T1_2.l T2_8.l T3_2.r T4_11.l T5_10.r suffix459 = some suffix460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.r.v).add T4_11.l.v).add T5_10.r.v) T1_2.l T2_8.l T3_2.r T4_11.l T5_10.r ([7874918631492290] ++ tail) = some tail from by
      intro tail
      rfl) suffix460
  | decide +kernel

theorem ok_root_2_11_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.r.v).add T4_11.r.v).add T5_10.l.v) T1_2.l T2_8.l T3_2.r T4_11.r T5_10.l suffix460 = some suffix461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.r.v).add T4_11.r.v).add T5_10.l.v) T1_2.l T2_8.l T3_2.r T4_11.r T5_10.l ([8388451580062362] ++ tail) = some tail from by
      intro tail
      rfl) suffix461
  | decide +kernel

theorem ok_root_2_11_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.r.v).add T4_11.r.v).add T5_10.r.v) T1_2.l T2_8.l T3_2.r T4_11.r T5_10.r suffix461 = some suffix470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.r.v).add T4_11.r.v).add T5_10.r.v) T1_2.l T2_8.l T3_2.r T4_11.r T5_10.r ([0, 21, 8125375395965930, 8581896822811634, 8256999399517326, 8424056095812338, 8230962578672474, 8678662151170842, 8397727971216290] ++ tail) = some tail from by
      intro tail
      rfl) suffix470
  | decide +kernel

theorem ok_root_2_11_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.l.v).add T4_11.l.v).add T5_10.l.v) T1_2.l T2_8.r T3_2.l T4_11.l T5_10.l suffix470 = some suffix470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.l.v).add T4_11.l.v).add T5_10.l.v) T1_2.l T2_8.r T3_2.l T4_11.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix470
  | decide +kernel

theorem ok_root_2_11_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.l.v).add T4_11.l.v).add T5_10.r.v) T1_2.l T2_8.r T3_2.l T4_11.l T5_10.r suffix470 = some suffix470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.l.v).add T4_11.l.v).add T5_10.r.v) T1_2.l T2_8.r T3_2.l T4_11.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix470
  | decide +kernel

theorem ok_root_2_11_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.l.v).add T4_11.r.v).add T5_10.l.v) T1_2.l T2_8.r T3_2.l T4_11.r T5_10.l suffix470 = some suffix470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.l.v).add T4_11.r.v).add T5_10.l.v) T1_2.l T2_8.r T3_2.l T4_11.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix470
  | decide +kernel

theorem ok_root_2_11_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.l.v).add T4_11.r.v).add T5_10.r.v) T1_2.l T2_8.r T3_2.l T4_11.r T5_10.r suffix470 = some suffix470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.l.v).add T4_11.r.v).add T5_10.r.v) T1_2.l T2_8.r T3_2.l T4_11.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix470
  | decide +kernel

theorem ok_root_2_11_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.r.v).add T4_11.l.v).add T5_10.l.v) T1_2.l T2_8.r T3_2.r T4_11.l T5_10.l suffix470 = some suffix470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.r.v).add T4_11.l.v).add T5_10.l.v) T1_2.l T2_8.r T3_2.r T4_11.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix470
  | decide +kernel

theorem ok_root_2_11_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.r.v).add T4_11.l.v).add T5_10.r.v) T1_2.l T2_8.r T3_2.r T4_11.l T5_10.r suffix470 = some suffix470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.r.v).add T4_11.l.v).add T5_10.r.v) T1_2.l T2_8.r T3_2.r T4_11.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix470
  | decide +kernel

theorem ok_root_2_11_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.r.v).add T4_11.r.v).add T5_10.l.v) T1_2.l T2_8.r T3_2.r T4_11.r T5_10.l suffix470 = some suffix470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.r.v).add T4_11.r.v).add T5_10.l.v) T1_2.l T2_8.r T3_2.r T4_11.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix470
  | decide +kernel

theorem ok_root_2_11_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.r.v).add T4_11.r.v).add T5_10.r.v) T1_2.l T2_8.r T3_2.r T4_11.r T5_10.r suffix470 = some suffix470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.r.v).add T4_11.r.v).add T5_10.r.v) T1_2.l T2_8.r T3_2.r T4_11.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix470
  | decide +kernel

theorem ok_root_2_11_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.l.v).add T4_11.l.v).add T5_10.l.v) T1_2.r T2_8.l T3_2.l T4_11.l T5_10.l suffix470 = some suffix477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.l.v).add T4_11.l.v).add T5_10.l.v) T1_2.r T2_8.l T3_2.l T4_11.l T5_10.l ([0, 21, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix477
  | decide +kernel

theorem ok_root_2_11_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.l.v).add T4_11.l.v).add T5_10.r.v) T1_2.r T2_8.l T3_2.l T4_11.l T5_10.r suffix477 = some suffix510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.l.v).add T4_11.l.v).add T5_10.r.v) T1_2.r T2_8.l T3_2.l T4_11.l T5_10.r ([0, 21, 21, 21, 21, 21, 21, 0, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 0, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827] ++ tail) = some tail from by
      intro tail
      rfl) suffix510
  | decide +kernel

theorem ok_root_2_11_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.l.v).add T4_11.r.v).add T5_10.l.v) T1_2.r T2_8.l T3_2.l T4_11.r T5_10.l suffix510 = some suffix514 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.l.v).add T4_11.r.v).add T5_10.l.v) T1_2.r T2_8.l T3_2.l T4_11.r T5_10.l ([0, 21, 8809544621563238, 891259736006532302] ++ tail) = some tail from by
      intro tail
      rfl) suffix514
  | decide +kernel

theorem ok_root_2_11_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.l.v).add T4_11.r.v).add T5_10.r.v) T1_2.r T2_8.l T3_2.l T4_11.r T5_10.r suffix514 = some suffix550 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.l.v).add T4_11.r.v).add T5_10.r.v) T1_2.r T2_8.l T3_2.l T4_11.r T5_10.r ([0, 8195195348249862, 7655008301919806, 8476065484537478, 178747488080404478, 1227224141908680310, 1856638378703855222, 7777304730443702, 0, 827, 21, 799628836680507390, 1172733375459393534, 827, 21, 71, 71, 827, 21, 21, 827, 827, 827, 2171798130838740510, 827, 827, 71, 827, 827, 827, 827, 827, 1173892639892708886, 1821119265575542302, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix550
  | decide +kernel

theorem ok_root_2_11_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.r.v).add T4_11.l.v).add T5_10.l.v) T1_2.r T2_8.l T3_2.r T4_11.l T5_10.l suffix550 = some suffix593 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.r.v).add T4_11.l.v).add T5_10.l.v) T1_2.r T2_8.l T3_2.r T4_11.l T5_10.l ([0, 21, 21, 21, 21, 21, 0, 827, 827, 21, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 21, 21, 0, 207, 207, 21, 207, 207, 21, 827, 21, 207, 21, 207, 207, 21, 827, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix593
  | decide +kernel

theorem ok_root_2_11_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.r.v).add T4_11.l.v).add T5_10.r.v) T1_2.r T2_8.l T3_2.r T4_11.l T5_10.r suffix593 = some suffix716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.r.v).add T4_11.l.v).add T5_10.r.v) T1_2.r T2_8.l T3_2.r T4_11.l T5_10.r ([0, 21, 21, 21, 21, 21, 21, 8046690786143082, 21, 21, 21, 0, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 0, 827, 827, 827, 827, 827, 21, 827, 827, 827, 827, 21, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 827, 21, 21, 0, 827, 827, 207, 827, 21, 21, 207, 207, 827, 21, 21, 827, 827, 207, 827, 21, 827, 207, 207, 827, 827, 827, 827, 21, 21, 21, 827, 0, 21, 21, 827, 7779044849249414, 21, 21, 8284236275702514, 269031691957427010, 21, 21, 21, 21, 827, 827, 827, 827, 773171010382035426, 1164483079833672210, 827, 916943395642980962, 827, 827, 827, 827, 21, 21, 827, 547604494841285654, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix716
  | decide +kernel

theorem ok_root_2_11_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.r.v).add T4_11.r.v).add T5_10.l.v) T1_2.r T2_8.l T3_2.r T4_11.r T5_10.l suffix716 = some suffix760 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.r.v).add T4_11.r.v).add T5_10.l.v) T1_2.r T2_8.l T3_2.r T4_11.r T5_10.l ([0, 8757488147114802, 207161544366943074, 8871888560884290, 306240864632744458, 21, 540427590689548730, 99075187841764082, 792479610705480338, 639506988218615898, 0, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 21, 207, 207, 207, 207, 207, 207, 207, 1116747579496007722, 801636446088882370, 21, 21, 8968448878529466] ++ tail) = some tail from by
      intro tail
      rfl) suffix760
  | decide +kernel

theorem ok_root_2_11_10_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.l T3_2.r.l T4_11.r.l T5_10.r.l suffix761 = some suffix762 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.l T3_2.r.l T4_11.r.l T5_10.r.l ([8388691779234762] ++ tail) = some tail from by
      intro tail
      rfl) suffix762
  | decide +kernel

theorem ok_root_2_11_10_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.l T3_2.r.l T4_11.r.l T5_10.r.r suffix762 = some suffix763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.l T3_2.r.l T4_11.r.l T5_10.r.r ([7967174620695718] ++ tail) = some tail from by
      intro tail
      rfl) suffix763
  | decide +kernel

theorem ok_root_2_11_10_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.l T3_2.r.l T4_11.r.r T5_10.r.l suffix763 = some suffix764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.l T3_2.r.l T4_11.r.r T5_10.r.l ([8713525062675582] ++ tail) = some tail from by
      intro tail
      rfl) suffix764
  | decide +kernel

theorem ok_root_2_11_10_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.l T3_2.r.l T4_11.r.r T5_10.r.r suffix764 = some suffix765 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.l T3_2.r.l T4_11.r.r T5_10.r.r ([8116279367364046] ++ tail) = some tail from by
      intro tail
      rfl) suffix765
  | decide +kernel

theorem ok_root_2_11_10_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.l T3_2.r.r T4_11.r.l T5_10.r.l suffix765 = some suffix766 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.l T3_2.r.r T4_11.r.l T5_10.r.l ([8547064017881810] ++ tail) = some tail from by
      intro tail
      rfl) suffix766
  | decide +kernel

theorem ok_root_2_11_10_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.l T3_2.r.r T4_11.r.l T5_10.r.r suffix766 = some suffix767 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.l T3_2.r.r T4_11.r.l T5_10.r.r ([8195872611961746] ++ tail) = some tail from by
      intro tail
      rfl) suffix767
  | decide +kernel

theorem ok_root_2_11_10_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.l T3_2.r.r T4_11.r.r T5_10.r.l suffix767 = some suffix768 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.l T3_2.r.r T4_11.r.r T5_10.r.l ([8907047246768906] ++ tail) = some tail from by
      intro tail
      rfl) suffix768
  | decide +kernel

theorem ok_root_2_11_10_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.l T3_2.r.r T4_11.r.r T5_10.r.r suffix768 = some suffix801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.l T3_2.r.r T4_11.r.r T5_10.r.r ([0, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 8441742720584594, 8257350958140394, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix801
  | decide +kernel

theorem ok_root_2_11_10_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.r T3_2.r.l T4_11.r.l T5_10.r.l suffix801 = some suffix802 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.r T3_2.r.l T4_11.r.l T5_10.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix802
  | decide +kernel

theorem ok_root_2_11_10_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.r T3_2.r.l T4_11.r.l T5_10.r.r suffix802 = some suffix803 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.r T3_2.r.l T4_11.r.l T5_10.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix803
  | decide +kernel

theorem ok_root_2_11_10_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.r T3_2.r.l T4_11.r.r T5_10.r.l suffix803 = some suffix803 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.r T3_2.r.l T4_11.r.r T5_10.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix803
  | decide +kernel

theorem ok_root_2_11_10_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.r T3_2.r.l T4_11.r.r T5_10.r.r suffix803 = some suffix804 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.r T3_2.r.l T4_11.r.r T5_10.r.r ([7874859288874526] ++ tail) = some tail from by
      intro tail
      rfl) suffix804
  | decide +kernel

theorem ok_root_2_11_10_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.r T3_2.r.r T4_11.r.l T5_10.r.l suffix804 = some suffix805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.r T3_2.r.r T4_11.r.l T5_10.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix805
  | decide +kernel

theorem ok_root_2_11_10_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.r T3_2.r.r T4_11.r.l T5_10.r.r suffix805 = some suffix806 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.r T3_2.r.r T4_11.r.l T5_10.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix806
  | decide +kernel

theorem ok_root_2_11_10_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.r T3_2.r.r T4_11.r.r T5_10.r.l suffix806 = some suffix807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.r T3_2.r.r T4_11.r.r T5_10.r.l ([8450333267037170] ++ tail) = some tail from by
      intro tail
      rfl) suffix807
  | decide +kernel

theorem ok_root_2_11_10_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.r T3_2.r.r T4_11.r.r T5_10.r.r suffix807 = some suffix808 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.r T3_2.r.r T4_11.r.r T5_10.r.r ([8116639700421782] ++ tail) = some tail from by
      intro tail
      rfl) suffix808
  | decide +kernel

theorem ok_root_2_11_10_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.l T3_2.r.l T4_11.r.l T5_10.r.l suffix808 = some suffix841 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.l T3_2.r.l T4_11.r.l T5_10.r.l ([0, 827, 827, 71, 71, 207, 827, 71, 71, 827, 827, 21, 71, 827, 827, 21, 71, 827, 827, 827, 71, 207, 827, 71, 71, 827, 827, 827, 827, 827, 827, 827, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix841
  | decide +kernel

theorem ok_root_2_11_10_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.l T3_2.r.l T4_11.r.l T5_10.r.r suffix841 = some suffix874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.l T3_2.r.l T4_11.r.l T5_10.r.r ([0, 827, 827, 71, 71, 71, 7585351210249710, 71, 71, 827, 21, 71, 71, 827, 21, 71, 71, 827, 827, 71, 71, 827, 827, 71, 71, 827, 827, 71, 71, 827, 827, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix874
  | decide +kernel

theorem ok_root_2_11_10_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.l T3_2.r.l T4_11.r.r T5_10.r.l suffix874 = some suffix905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.l T3_2.r.l T4_11.r.r T5_10.r.l ([0, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 494767673826090734, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix905
  | decide +kernel

theorem ok_root_2_11_10_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.l T3_2.r.l T4_11.r.r T5_10.r.r suffix905 = some suffix938 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.l T3_2.r.l T4_11.r.r T5_10.r.r ([0, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix938
  | decide +kernel

theorem ok_root_2_11_10_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.l T3_2.r.r T4_11.r.l T5_10.r.l suffix938 = some suffix971 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.l T3_2.r.r T4_11.r.l T5_10.r.l ([0, 207, 207, 71, 71, 207, 207, 207, 71, 207, 21, 207, 71, 207, 207, 207, 207, 207, 207, 207, 71, 207, 207, 207, 71, 207, 207, 207, 71, 207, 207, 207, 207] ++ tail) = some tail from by
      intro tail
      rfl) suffix971
  | decide +kernel

theorem ok_root_2_11_10_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.l T3_2.r.r T4_11.r.l T5_10.r.r suffix971 = some suffix1004 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.l T3_2.r.r T4_11.r.l T5_10.r.r ([0, 8266266912082890, 7857926662925478, 71, 71, 207, 8064608744029090, 71, 71, 21, 21, 71, 71, 21, 7866791425117302, 71, 71, 207, 827, 71, 71, 207, 574898470841793266, 71, 71, 827, 827, 71, 71, 207, 79458857783029046, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix1004
  | decide +kernel

theorem ok_root_2_11_10_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.l T3_2.r.r T4_11.r.r T5_10.r.l suffix1004 = some suffix1037 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.l T3_2.r.r T4_11.r.r T5_10.r.l ([0, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 207, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 207, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix1037
  | decide +kernel

theorem ok_root_2_11_10_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.l T3_2.r.r T4_11.r.r T5_10.r.r suffix1037 = some suffix1070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.l T3_2.r.r T4_11.r.r T5_10.r.r ([0, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix1070
  | decide +kernel

theorem ok_root_2_11_10_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.r T3_2.r.l T4_11.r.l T5_10.r.l suffix1070 = some suffix1071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.r T3_2.r.l T4_11.r.l T5_10.r.l ([7786855685737934] ++ tail) = some tail from by
      intro tail
      rfl) suffix1071
  | decide +kernel

theorem ok_root_2_11_10_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.r T3_2.r.l T4_11.r.l T5_10.r.r suffix1071 = some suffix1072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.r T3_2.r.l T4_11.r.l T5_10.r.r ([7031409089511334] ++ tail) = some tail from by
      intro tail
      rfl) suffix1072
  | decide +kernel

theorem ok_root_2_11_10_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.r T3_2.r.l T4_11.r.r T5_10.r.l suffix1072 = some suffix1073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.r T3_2.r.l T4_11.r.r T5_10.r.l ([8080967315070814] ++ tail) = some tail from by
      intro tail
      rfl) suffix1073
  | decide +kernel

theorem ok_root_2_11_10_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.r T3_2.r.l T4_11.r.r T5_10.r.r suffix1073 = some suffix1074 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.r T3_2.r.l T4_11.r.r T5_10.r.r ([610398951207608262] ++ tail) = some tail from by
      intro tail
      rfl) suffix1074
  | decide +kernel

theorem ok_root_2_11_10_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.r T3_2.r.r T4_11.r.l T5_10.r.l suffix1074 = some suffix1075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.r T3_2.r.r T4_11.r.l T5_10.r.l ([8081472642452502] ++ tail) = some tail from by
      intro tail
      rfl) suffix1075
  | decide +kernel

theorem ok_root_2_11_10_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.r T3_2.r.r T4_11.r.l T5_10.r.r suffix1075 = some suffix1076 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.r T3_2.r.r T4_11.r.l T5_10.r.r ([7558929128975678] ++ tail) = some tail from by
      intro tail
      rfl) suffix1076
  | decide +kernel

theorem ok_root_2_11_10_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.r T3_2.r.r T4_11.r.r T5_10.r.l suffix1076 = some suffix1077 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.r T3_2.r.r T4_11.r.r T5_10.r.l ([8450273564757166] ++ tail) = some tail from by
      intro tail
      rfl) suffix1077
  | decide +kernel

theorem ok_root_2_11_10_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.r T3_2.r.r T4_11.r.r T5_10.r.r suffix1077 = some suffix1078 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.r T3_2.r.r T4_11.r.r T5_10.r.r ([7734422255259222] ++ tail) = some tail from by
      intro tail
      rfl) suffix1078
  | decide +kernel

theorem ok_root_2_11_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.r.v).add T4_11.r.v).add T5_10.r.v) T1_2.r T2_8.l T3_2.r T4_11.r T5_10.r suffix760 = some suffix1078 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_8.l T3_2.r T4_11.r T5_10.r suffix761 = some suffix1078
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix808)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix801)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix765)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix762)
            · exact ok_root_2_11_10_b23_b0
            · exact ok_root_2_11_10_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix764)
            · exact ok_root_2_11_10_b23_b2
            · exact ok_root_2_11_10_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix767)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix766)
            · exact ok_root_2_11_10_b23_b4
            · exact ok_root_2_11_10_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix768)
            · exact ok_root_2_11_10_b23_b6
            · exact ok_root_2_11_10_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix804)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix803)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix802)
            · exact ok_root_2_11_10_b23_b8
            · exact ok_root_2_11_10_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix803)
            · exact ok_root_2_11_10_b23_b10
            · exact ok_root_2_11_10_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix806)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix805)
            · exact ok_root_2_11_10_b23_b12
            · exact ok_root_2_11_10_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix807)
            · exact ok_root_2_11_10_b23_b14
            · exact ok_root_2_11_10_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1070)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix938)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix874)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix841)
            · exact ok_root_2_11_10_b23_b16
            · exact ok_root_2_11_10_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix905)
            · exact ok_root_2_11_10_b23_b18
            · exact ok_root_2_11_10_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1004)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix971)
            · exact ok_root_2_11_10_b23_b20
            · exact ok_root_2_11_10_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1037)
            · exact ok_root_2_11_10_b23_b22
            · exact ok_root_2_11_10_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1074)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1072)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1071)
            · exact ok_root_2_11_10_b23_b24
            · exact ok_root_2_11_10_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1073)
            · exact ok_root_2_11_10_b23_b26
            · exact ok_root_2_11_10_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1076)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1075)
            · exact ok_root_2_11_10_b23_b28
            · exact ok_root_2_11_10_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1077)
            · exact ok_root_2_11_10_b23_b30
            · exact ok_root_2_11_10_b23_b31

theorem ok_root_2_11_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.l.v).add T4_11.l.v).add T5_10.l.v) T1_2.r T2_8.r T3_2.l T4_11.l T5_10.l suffix1078 = some suffix1078 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.l.v).add T4_11.l.v).add T5_10.l.v) T1_2.r T2_8.r T3_2.l T4_11.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1078
  | decide +kernel

theorem ok_root_2_11_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.l.v).add T4_11.l.v).add T5_10.r.v) T1_2.r T2_8.r T3_2.l T4_11.l T5_10.r suffix1078 = some suffix1078 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.l.v).add T4_11.l.v).add T5_10.r.v) T1_2.r T2_8.r T3_2.l T4_11.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1078
  | decide +kernel

theorem ok_root_2_11_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.l.v).add T4_11.r.v).add T5_10.l.v) T1_2.r T2_8.r T3_2.l T4_11.r T5_10.l suffix1078 = some suffix1078 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.l.v).add T4_11.r.v).add T5_10.l.v) T1_2.r T2_8.r T3_2.l T4_11.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1078
  | decide +kernel

theorem ok_root_2_11_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.l.v).add T4_11.r.v).add T5_10.r.v) T1_2.r T2_8.r T3_2.l T4_11.r T5_10.r suffix1078 = some suffix1078 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.l.v).add T4_11.r.v).add T5_10.r.v) T1_2.r T2_8.r T3_2.l T4_11.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1078
  | decide +kernel

theorem ok_root_2_11_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.r.v).add T4_11.l.v).add T5_10.l.v) T1_2.r T2_8.r T3_2.r T4_11.l T5_10.l suffix1078 = some suffix1079 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.r.v).add T4_11.l.v).add T5_10.l.v) T1_2.r T2_8.r T3_2.r T4_11.l T5_10.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1079
  | decide +kernel

theorem ok_root_2_11_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.r.v).add T4_11.l.v).add T5_10.r.v) T1_2.r T2_8.r T3_2.r T4_11.l T5_10.r suffix1079 = some suffix1080 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.r.v).add T4_11.l.v).add T5_10.r.v) T1_2.r T2_8.r T3_2.r T4_11.l T5_10.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1080
  | decide +kernel

theorem ok_root_2_11_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.r.v).add T4_11.r.v).add T5_10.l.v) T1_2.r T2_8.r T3_2.r T4_11.r T5_10.l suffix1080 = some suffix1081 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.r.v).add T4_11.r.v).add T5_10.l.v) T1_2.r T2_8.r T3_2.r T4_11.r T5_10.l ([7914682729032434] ++ tail) = some tail from by
      intro tail
      rfl) suffix1081
  | decide +kernel

theorem ok_root_2_11_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.r.v).add T4_11.r.v).add T5_10.r.v) T1_2.r T2_8.r T3_2.r T4_11.r T5_10.r suffix1081 = some suffix1082 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.r.v).add T4_11.r.v).add T5_10.r.v) T1_2.r T2_8.r T3_2.r T4_11.r T5_10.r ([7620451321916418] ++ tail) = some tail from by
      intro tail
      rfl) suffix1082
  | decide +kernel

theorem ok_root_2_11_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_8.v).add T3_2.v).add T4_11.v).add T5_10.v) T1_2 T2_8 T3_2 T4_11 T5_10 suffix454 = some suffix1082 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_8 T3_2 T4_11 T5_10 suffix455 = some suffix1082
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix470)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix470)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix458)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix457)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix456)
            · exact ok_root_2_11_10_b0
            · exact ok_root_2_11_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix457)
            · exact ok_root_2_11_10_b2
            · exact ok_root_2_11_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix460)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix459)
            · exact ok_root_2_11_10_b4
            · exact ok_root_2_11_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix461)
            · exact ok_root_2_11_10_b6
            · exact ok_root_2_11_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix470)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix470)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix470)
            · exact ok_root_2_11_10_b8
            · exact ok_root_2_11_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix470)
            · exact ok_root_2_11_10_b10
            · exact ok_root_2_11_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix470)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix470)
            · exact ok_root_2_11_10_b12
            · exact ok_root_2_11_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix470)
            · exact ok_root_2_11_10_b14
            · exact ok_root_2_11_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1078)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix550)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix510)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix477)
            · exact ok_root_2_11_10_b16
            · exact ok_root_2_11_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix514)
            · exact ok_root_2_11_10_b18
            · exact ok_root_2_11_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix716)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix593)
            · exact ok_root_2_11_10_b20
            · exact ok_root_2_11_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix760)
            · exact ok_root_2_11_10_b22
            · exact ok_root_2_11_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1078)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1078)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1078)
            · exact ok_root_2_11_10_b24
            · exact ok_root_2_11_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1078)
            · exact ok_root_2_11_10_b26
            · exact ok_root_2_11_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1080)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1079)
            · exact ok_root_2_11_10_b28
            · exact ok_root_2_11_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1081)
            · exact ok_root_2_11_10_b30
            · exact ok_root_2_11_10_b31

theorem ok_root_2_11_11 : run_root_2_11 T5_11 suffix1082 = some suffix1290 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_11 ([0, 7444150909406646, 7813671706028922, 0, 7888318576807038, 7888147222179190, 8037860433873890, 8099201546513502, 7743569106636158, 0, 1158146380876976054, 0, 114941894971330558, 907179335457546238, 1810807430272278526, 2423551362538151478, 2936355184408001950, 0, 21, 7778941904292926, 537524842487066294, 727423127573580794, 21, 0, 7444588157537798, 123729929239048190, 43306139862052862, 915844228923346942, 7796328342621334, 259426809348271494, 0, 71, 7725942753652094, 71, 7673054890864190, 8160842674080770, 7897380458867862, 71, 7897234761035022, 7932273422806278, 71, 1, 8064171667442766, 7849019294715086, 71, 7840094658555198, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 7585505627860398, 71, 71, 60987260197163006, 7295107028877246, 7699631792491726, 7717061243194782, 7154930986725206, 0, 420809089658343422, 996619326013796246, 71, 1235085677625802750, 6961734181039990, 654785558406549254, 71, 762608067158749166, 21, 681973527670996990, 21, 71, 645716581163511806, 827, 2135163617116597726, 71, 2351037332545232518, 827, 1865325870958980414, 71, 2045179585440746974, 827, 1613115196463890430, 2053975679133171566, 827, 1577227436370087486, 71, 1730103533535960806, 1982050025665375798, 0, 71, 71, 71, 71, 71, 71, 71, 71, 71, 1, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 2549046036723695270, 0, 133414058021498246, 727291332206800158, 71, 456899741941444310, 403805674056641490, 853673296102468538, 71, 637474254558497942, 7278101539376726, 340043517292482182, 71, 132737368936288254, 43553077217414446, 538474227593506006, 71, 223222425476058638, 1015055850435644702, 1604526110360726670, 71, 71, 1132632736237677330, 1523953554537745202, 71, 1469673130785467406, 672826345337622182, 1307394088254786982, 71, 1397254974963486278, 727308993112321230, 1181715330438188182, 71, 1095962400087223694, 1442405319734259022, 0, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 1937225135448067614, 681551821886275582, 1334344683769307110, 2089934107692810214, 6821134492061486, 933780037153214070, 366906494845591550, 1343154605228302174, 2117034868496625542, 6996799941197366] ++ tail) = some tail from by
      intro tail
      rfl) suffix1290
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_08
