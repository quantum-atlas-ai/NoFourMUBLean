import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell05_00.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_8_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_8.r.v).add T5_8.l.v) T1_5.l T2_0.l T3_8.r T4_8.r T5_8.l suffix2485 = some suffix2485 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_8.r.v).add T5_8.l.v) T1_5.l T2_0.l T3_8.r T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2485
  | decide +kernel

theorem ok_root_8_8_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_8.r.v).add T5_8.r.v) T1_5.l T2_0.l T3_8.r T4_8.r T5_8.r suffix2485 = some suffix2488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_8.r.v).add T5_8.r.v) T1_5.l T2_0.l T3_8.r T4_8.r T5_8.r ([0, 2207704780328332310, 1307569820809702958] ++ tail) = some tail from by
      intro tail
      rfl) suffix2488
  | decide +kernel

theorem ok_root_8_8_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.l.v).add T5_8.l.v) T1_5.l T2_0.r T3_8.l T4_8.l T5_8.l suffix2488 = some suffix2488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.l.v).add T5_8.l.v) T1_5.l T2_0.r T3_8.l T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2488
  | decide +kernel

theorem ok_root_8_8_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.l.v).add T5_8.r.v) T1_5.l T2_0.r T3_8.l T4_8.l T5_8.r suffix2488 = some suffix2488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.l.v).add T5_8.r.v) T1_5.l T2_0.r T3_8.l T4_8.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2488
  | decide +kernel

theorem ok_root_8_8_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.r.v).add T5_8.l.v) T1_5.l T2_0.r T3_8.l T4_8.r T5_8.l suffix2488 = some suffix2488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.r.v).add T5_8.l.v) T1_5.l T2_0.r T3_8.l T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2488
  | decide +kernel

theorem ok_root_8_8_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.r.v).add T5_8.r.v) T1_5.l T2_0.r T3_8.l T4_8.r T5_8.r suffix2488 = some suffix2488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.r.v).add T5_8.r.v) T1_5.l T2_0.r T3_8.l T4_8.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2488
  | decide +kernel

theorem ok_root_8_8_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.l.v).add T5_8.l.v) T1_5.l T2_0.r T3_8.r T4_8.l T5_8.l suffix2488 = some suffix2489 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.l.v).add T5_8.l.v) T1_5.l T2_0.r T3_8.r T4_8.l T5_8.l ([2929656716560336370] ++ tail) = some tail from by
      intro tail
      rfl) suffix2489
  | decide +kernel

theorem ok_root_8_8_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.l.v).add T5_8.r.v) T1_5.l T2_0.r T3_8.r T4_8.l T5_8.r suffix2489 = some suffix2498 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.l.v).add T5_8.r.v) T1_5.l T2_0.r T3_8.r T4_8.l T5_8.r ([0, 2803283308240516202, 1930358645874595346, 9, 908296715942939146, 1722859219502123090, 962401475532646786, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2498
  | decide +kernel

theorem ok_root_8_8_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.r.v).add T5_8.l.v) T1_5.l T2_0.r T3_8.r T4_8.r T5_8.l suffix2498 = some suffix2498 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.r.v).add T5_8.l.v) T1_5.l T2_0.r T3_8.r T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2498
  | decide +kernel

theorem ok_root_8_8_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.r.v).add T5_8.r.v) T1_5.l T2_0.r T3_8.r T4_8.r T5_8.r suffix2498 = some suffix2498 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.r.v).add T5_8.r.v) T1_5.l T2_0.r T3_8.r T4_8.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2498
  | decide +kernel

theorem ok_root_8_8_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.l.v).add T4_8.l.v).add T5_8.l.v) T1_5.r T2_0.l T3_8.l T4_8.l T5_8.l suffix2498 = some suffix2498 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.l.v).add T4_8.l.v).add T5_8.l.v) T1_5.r T2_0.l T3_8.l T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2498
  | decide +kernel

theorem ok_root_8_8_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.l.v).add T4_8.l.v).add T5_8.r.v) T1_5.r T2_0.l T3_8.l T4_8.l T5_8.r suffix2498 = some suffix2499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.l.v).add T4_8.l.v).add T5_8.r.v) T1_5.r T2_0.l T3_8.l T4_8.l T5_8.r ([7933143988866238] ++ tail) = some tail from by
      intro tail
      rfl) suffix2499
  | decide +kernel

theorem ok_root_8_8_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.l.v).add T4_8.r.v).add T5_8.l.v) T1_5.r T2_0.l T3_8.l T4_8.r T5_8.l suffix2499 = some suffix2499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.l.v).add T4_8.r.v).add T5_8.l.v) T1_5.r T2_0.l T3_8.l T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2499
  | decide +kernel

theorem ok_root_8_8_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.l.v).add T4_8.r.v).add T5_8.r.v) T1_5.r T2_0.l T3_8.l T4_8.r T5_8.r suffix2499 = some suffix2499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.l.v).add T4_8.r.v).add T5_8.r.v) T1_5.r T2_0.l T3_8.l T4_8.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2499
  | decide +kernel

theorem ok_root_8_8_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.r.v).add T4_8.l.v).add T5_8.l.v) T1_5.r T2_0.l T3_8.r T4_8.l T5_8.l suffix2499 = some suffix2500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.r.v).add T4_8.l.v).add T5_8.l.v) T1_5.r T2_0.l T3_8.r T4_8.l T5_8.l ([1920411403375643774] ++ tail) = some tail from by
      intro tail
      rfl) suffix2500
  | decide +kernel

theorem ok_root_8_8_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.r.v).add T4_8.l.v).add T5_8.r.v) T1_5.r T2_0.l T3_8.r T4_8.l T5_8.r suffix2500 = some suffix2510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.r.v).add T4_8.l.v).add T5_8.r.v) T1_5.r T2_0.l T3_8.r T4_8.l T5_8.r ([0, 7656058954845590, 690928705497669558, 7506603043016366, 7146469439778782, 7840802250714326, 358418675874622974, 7814397043117382, 241667583435451814, 7884529991675182] ++ tail) = some tail from by
      intro tail
      rfl) suffix2510
  | decide +kernel

theorem ok_root_8_8_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.r.v).add T4_8.r.v).add T5_8.l.v) T1_5.r T2_0.l T3_8.r T4_8.r T5_8.l suffix2510 = some suffix2510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.r.v).add T4_8.r.v).add T5_8.l.v) T1_5.r T2_0.l T3_8.r T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2510
  | decide +kernel

theorem ok_root_8_8_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.r.v).add T4_8.r.v).add T5_8.r.v) T1_5.r T2_0.l T3_8.r T4_8.r T5_8.r suffix2510 = some suffix2510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.r.v).add T4_8.r.v).add T5_8.r.v) T1_5.r T2_0.l T3_8.r T4_8.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2510
  | decide +kernel

theorem ok_root_8_8_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.l.v).add T4_8.l.v).add T5_8.l.v) T1_5.r T2_0.r T3_8.l T4_8.l T5_8.l suffix2510 = some suffix2510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.l.v).add T4_8.l.v).add T5_8.l.v) T1_5.r T2_0.r T3_8.l T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2510
  | decide +kernel

theorem ok_root_8_8_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.l.v).add T4_8.l.v).add T5_8.r.v) T1_5.r T2_0.r T3_8.l T4_8.l T5_8.r suffix2510 = some suffix2510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.l.v).add T4_8.l.v).add T5_8.r.v) T1_5.r T2_0.r T3_8.l T4_8.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2510
  | decide +kernel

theorem ok_root_8_8_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.l.v).add T4_8.r.v).add T5_8.l.v) T1_5.r T2_0.r T3_8.l T4_8.r T5_8.l suffix2510 = some suffix2510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.l.v).add T4_8.r.v).add T5_8.l.v) T1_5.r T2_0.r T3_8.l T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2510
  | decide +kernel

theorem ok_root_8_8_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.l.v).add T4_8.r.v).add T5_8.r.v) T1_5.r T2_0.r T3_8.l T4_8.r T5_8.r suffix2510 = some suffix2510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.l.v).add T4_8.r.v).add T5_8.r.v) T1_5.r T2_0.r T3_8.l T4_8.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2510
  | decide +kernel

theorem ok_root_8_8_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.r.v).add T4_8.l.v).add T5_8.l.v) T1_5.r T2_0.r T3_8.r T4_8.l T5_8.l suffix2510 = some suffix2510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.r.v).add T4_8.l.v).add T5_8.l.v) T1_5.r T2_0.r T3_8.r T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2510
  | decide +kernel

theorem ok_root_8_8_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.r.v).add T4_8.l.v).add T5_8.r.v) T1_5.r T2_0.r T3_8.r T4_8.l T5_8.r suffix2510 = some suffix2515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.r.v).add T4_8.l.v).add T5_8.r.v) T1_5.r T2_0.r T3_8.r T4_8.l T5_8.r ([0, 13, 161099477341105130, 9, 8029690919242886] ++ tail) = some tail from by
      intro tail
      rfl) suffix2515
  | decide +kernel

theorem ok_root_8_8_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.r.v).add T4_8.r.v).add T5_8.l.v) T1_5.r T2_0.r T3_8.r T4_8.r T5_8.l suffix2515 = some suffix2515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.r.v).add T4_8.r.v).add T5_8.l.v) T1_5.r T2_0.r T3_8.r T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2515
  | decide +kernel

theorem ok_root_8_8_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.r.v).add T4_8.r.v).add T5_8.r.v) T1_5.r T2_0.r T3_8.r T4_8.r T5_8.r suffix2515 = some suffix2515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.r.v).add T4_8.r.v).add T5_8.r.v) T1_5.r T2_0.r T3_8.r T4_8.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2515
  | decide +kernel

theorem ok_root_8_8_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_0.v).add T3_8.v).add T4_8.v).add T5_8.v) T1_5 T2_0 T3_8 T4_8 T5_8 suffix2214 = some suffix2515 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_0 T3_8 T4_8 T5_8 suffix2215 = some suffix2515
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2498)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2488)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2219)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2219)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2215)
            · exact ok_root_8_8_8_b0
            · exact ok_root_8_8_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2219)
            · exact ok_root_8_8_8_b2
            · exact ok_root_8_8_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2485)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2225)
            · exact ok_root_8_8_8_b4
            · exact ok_root_8_8_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2485)
            · exact ok_root_8_8_8_b6
            · exact ok_root_8_8_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2488)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2488)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2488)
            · exact ok_root_8_8_8_b8
            · exact ok_root_8_8_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2488)
            · exact ok_root_8_8_8_b10
            · exact ok_root_8_8_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2498)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2489)
            · exact ok_root_8_8_8_b12
            · exact ok_root_8_8_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2498)
            · exact ok_root_8_8_8_b14
            · exact ok_root_8_8_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2510)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2499)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2499)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2498)
            · exact ok_root_8_8_8_b16
            · exact ok_root_8_8_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2499)
            · exact ok_root_8_8_8_b18
            · exact ok_root_8_8_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2510)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2500)
            · exact ok_root_8_8_8_b20
            · exact ok_root_8_8_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2510)
            · exact ok_root_8_8_8_b22
            · exact ok_root_8_8_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2510)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2510)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2510)
            · exact ok_root_8_8_8_b24
            · exact ok_root_8_8_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2510)
            · exact ok_root_8_8_8_b26
            · exact ok_root_8_8_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2515)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2510)
            · exact ok_root_8_8_8_b28
            · exact ok_root_8_8_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2515)
            · exact ok_root_8_8_8_b30
            · exact ok_root_8_8_8_b31

theorem ok_root_8_8_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_0.l T3_8.l T4_8.l T5_9.l suffix2516 = some suffix2521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_0.l T3_8.l T4_8.l T5_9.l ([0, 250990973888203722, 8029372916067374, 7888875979213958, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2521
  | decide +kernel

theorem ok_root_8_8_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_0.l T3_8.l T4_8.l T5_9.r suffix2521 = some suffix2522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_0.l T3_8.l T4_8.l T5_9.r ([7941266250386582] ++ tail) = some tail from by
      intro tail
      rfl) suffix2522
  | decide +kernel

theorem ok_root_8_8_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_0.l T3_8.l T4_8.r T5_9.l suffix2522 = some suffix2522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_0.l T3_8.l T4_8.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2522
  | decide +kernel

theorem ok_root_8_8_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_0.l T3_8.l T4_8.r T5_9.r suffix2522 = some suffix2522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_0.l T3_8.l T4_8.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2522
  | decide +kernel

theorem ok_root_8_8_9_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_8.l.l T5_9.l.l suffix2523 = some suffix2556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_8.l.l T5_9.l.l ([0, 521004705815485202, 62072722795101106, 763935305981971226, 341001359424764826, 511, 511, 691851383794477914, 511, 764190225176074770, 359222320091544250, 953104005208259138, 575144525223254722, 701218960870406642, 511, 926082424623921722, 467137273233791706, 855, 855, 340772914409032790, 7858183874661534, 855, 855, 178652201226038510, 7849293485165758, 855, 855, 565944022375238514, 232985362881801178, 855, 855, 457884053957127098, 52933728173771814] ++ tail) = some tail from by
      intro tail
      rfl) suffix2556
  | decide +kernel

theorem ok_root_8_8_9_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_8.l.l T5_9.l.r suffix2556 = some suffix2557 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_8.l.l T5_9.l.r ([8099552874564630] ++ tail) = some tail from by
      intro tail
      rfl) suffix2557
  | decide +kernel

theorem ok_root_8_8_9_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_8.l.r T5_9.l.l suffix2557 = some suffix2558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_8.l.r T5_9.l.l ([655901622763621362] ++ tail) = some tail from by
      intro tail
      rfl) suffix2558
  | decide +kernel

theorem ok_root_8_8_9_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_8.l.r T5_9.l.r suffix2558 = some suffix2559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_8.l.r T5_9.l.r ([7941557746339022] ++ tail) = some tail from by
      intro tail
      rfl) suffix2559
  | decide +kernel

theorem ok_root_8_8_9_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_8.l.l T5_9.l.l suffix2559 = some suffix2592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_8.l.l T5_9.l.l ([0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 7497891977940422, 511, 511, 511, 511, 511, 7941721030552598, 511, 322811283867790366, 7950405538270286, 223, 511, 115689741603286230, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix2592
  | decide +kernel

theorem ok_root_8_8_9_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_8.l.l T5_9.l.r suffix2592 = some suffix2625 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_8.l.l T5_9.l.r ([0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 8134625778732038, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix2625
  | decide +kernel

theorem ok_root_8_8_9_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_8.l.r T5_9.l.l suffix2625 = some suffix2658 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_8.l.r T5_9.l.l ([0, 934614995632401354, 511, 1182040382153386946, 955, 511, 511, 955, 955, 1132913927746710130, 620022294901717778, 1317324103856573090, 862935307177110298, 1209316903406717578, 511, 955, 955, 367425376913763710, 7655981209759086, 700401538398989598, 232572260042059102, 187096931563212542, 511, 646077151361404502, 34343653722263174, 628730714756246530, 178836713021230190, 889684475165535202, 466785708685470782, 547569293289229478, 7743916278041862, 880501517258976374, 349657011311062230] ++ tail) = some tail from by
      intro tail
      rfl) suffix2658
  | decide +kernel

theorem ok_root_8_8_9_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_8.l.r T5_9.l.r suffix2658 = some suffix2659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_8.l.r T5_9.l.r ([7958986941574438] ++ tail) = some tail from by
      intro tail
      rfl) suffix2659
  | decide +kernel

theorem ok_root_8_8_9_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_8.l.l T5_9.l.l suffix2659 = some suffix2660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_8.l.l T5_9.l.l ([629310823104354882] ++ tail) = some tail from by
      intro tail
      rfl) suffix2660
  | decide +kernel

theorem ok_root_8_8_9_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_8.l.l T5_9.l.r suffix2660 = some suffix2661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_8.l.l T5_9.l.r ([8231657034357642] ++ tail) = some tail from by
      intro tail
      rfl) suffix2661
  | decide +kernel

theorem ok_root_8_8_9_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_8.l.r T5_9.l.l suffix2661 = some suffix2662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_8.l.r T5_9.l.l ([962207854111967914] ++ tail) = some tail from by
      intro tail
      rfl) suffix2662
  | decide +kernel

theorem ok_root_8_8_9_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_8.l.r T5_9.l.r suffix2662 = some suffix2663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_8.l.r T5_9.l.r ([422180338717944730] ++ tail) = some tail from by
      intro tail
      rfl) suffix2663
  | decide +kernel

theorem ok_root_8_8_9_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_8.l.l T5_9.l.l suffix2663 = some suffix2696 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_8.l.l T5_9.l.l ([0, 944518730656168018, 511, 1142299105598609658, 647351523993729474, 511, 511, 1209870640655718498, 511, 1210195889939298122, 728701958381672498, 1344987408389969938, 917505911805016266, 1179, 1179, 1444110503347975986, 899654103577655330, 223, 8240453244803874, 620048739015334602, 179096004492073826, 223, 511, 1179, 8135037475175306, 665374795905628530, 242383704808528418, 872241457630673346, 485265986592873050, 223, 1179, 1179, 350329418506558002] ++ tail) = some tail from by
      intro tail
      rfl) suffix2696
  | decide +kernel

theorem ok_root_8_8_9_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_8.l.l T5_9.l.r suffix2696 = some suffix2697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_8.l.l T5_9.l.r ([8477569916787458] ++ tail) = some tail from by
      intro tail
      rfl) suffix2697
  | decide +kernel

theorem ok_root_8_8_9_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_8.l.r T5_9.l.l suffix2697 = some suffix2698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_8.l.r T5_9.l.l ([1088229487431101034] ++ tail) = some tail from by
      intro tail
      rfl) suffix2698
  | decide +kernel

theorem ok_root_8_8_9_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_8.l.r T5_9.l.r suffix2698 = some suffix2699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_8.l.r T5_9.l.r ([350232592763632538] ++ tail) = some tail from by
      intro tail
      rfl) suffix2699
  | decide +kernel

theorem ok_root_8_8_9_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_8.l.l T5_9.l.l suffix2699 = some suffix2700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_8.l.l T5_9.l.l ([7875621902904518] ++ tail) = some tail from by
      intro tail
      rfl) suffix2700
  | decide +kernel

theorem ok_root_8_8_9_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_8.l.l T5_9.l.r suffix2700 = some suffix2701 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_8.l.l T5_9.l.r ([7994034428103790] ++ tail) = some tail from by
      intro tail
      rfl) suffix2701
  | decide +kernel

theorem ok_root_8_8_9_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_8.l.r T5_9.l.l suffix2701 = some suffix2702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_8.l.r T5_9.l.l ([7735171707743590] ++ tail) = some tail from by
      intro tail
      rfl) suffix2702
  | decide +kernel

theorem ok_root_8_8_9_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_8.l.r T5_9.l.r suffix2702 = some suffix2703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_8.l.r T5_9.l.r ([7915075397119182] ++ tail) = some tail from by
      intro tail
      rfl) suffix2703
  | decide +kernel

theorem ok_root_8_8_9_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_8.l.l T5_9.l.l suffix2703 = some suffix2736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_8.l.l T5_9.l.l ([0, 855, 855, 7568037811334638, 7822742475091254, 855, 855, 7488821727784606, 7813834972720534, 223, 855, 7691208581795126, 7888764477729974, 223, 855, 7655938561781142, 7906219459529966, 855, 855, 7629468988444134, 855, 855, 855, 7567853655740030, 7805021846498726, 855, 855, 7717455453867350, 855, 223, 855, 7690990100041142, 7884203649920286] ++ tail) = some tail from by
      intro tail
      rfl) suffix2736
  | decide +kernel

theorem ok_root_8_8_9_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_8.l.l T5_9.l.r suffix2736 = some suffix2737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_8.l.l T5_9.l.r ([8064188717313190] ++ tail) = some tail from by
      intro tail
      rfl) suffix2737
  | decide +kernel

theorem ok_root_8_8_9_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_8.l.r T5_9.l.l suffix2737 = some suffix2738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_8.l.r T5_9.l.l ([7585681302179398] ++ tail) = some tail from by
      intro tail
      rfl) suffix2738
  | decide +kernel

theorem ok_root_8_8_9_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_8.l.r T5_9.l.r suffix2738 = some suffix2739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_8.l.r T5_9.l.r ([7906176467930422] ++ tail) = some tail from by
      intro tail
      rfl) suffix2739
  | decide +kernel

theorem ok_root_8_8_9_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_8.l.l T5_9.l.l suffix2739 = some suffix2740 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_8.l.l T5_9.l.l ([8012063996480558] ++ tail) = some tail from by
      intro tail
      rfl) suffix2740
  | decide +kernel

theorem ok_root_8_8_9_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_8.l.l T5_9.l.r suffix2740 = some suffix2741 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_8.l.l T5_9.l.r ([8064514514488350] ++ tail) = some tail from by
      intro tail
      rfl) suffix2741
  | decide +kernel

theorem ok_root_8_8_9_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_8.l.r T5_9.l.l suffix2741 = some suffix2742 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_8.l.r T5_9.l.l ([386019832231693326] ++ tail) = some tail from by
      intro tail
      rfl) suffix2742
  | decide +kernel

theorem ok_root_8_8_9_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_8.l.r T5_9.l.r suffix2742 = some suffix2743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_8.l.r T5_9.l.r ([8003156251094158] ++ tail) = some tail from by
      intro tail
      rfl) suffix2743
  | decide +kernel

theorem ok_root_8_8_9_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_8.l.l T5_9.l.l suffix2743 = some suffix2776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_8.l.l T5_9.l.l ([0, 223, 855, 142851965186821190, 7967997774605366, 223, 1179, 1179, 8011832428809286, 223, 8170179031735130, 440045491408825130, 89059247856303010, 223, 1179, 1179, 1179, 223, 855, 7796667284303062, 7923948849843326, 223, 855, 7796568709598470, 7950217079401630, 223, 8064583242353634, 25872715494542422, 7976811081018406, 223, 1179, 1179, 8020654300023838] ++ tail) = some tail from by
      intro tail
      rfl) suffix2776
  | decide +kernel

theorem ok_root_8_8_9_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_8.l.l T5_9.l.r suffix2776 = some suffix2777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_8.l.l T5_9.l.r ([8169835945692174] ++ tail) = some tail from by
      intro tail
      rfl) suffix2777
  | decide +kernel

theorem ok_root_8_8_9_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_8.l.r T5_9.l.l suffix2777 = some suffix2778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_8.l.r T5_9.l.l ([313953489345293438] ++ tail) = some tail from by
      intro tail
      rfl) suffix2778
  | decide +kernel

theorem ok_root_8_8_9_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_8.l.r T5_9.l.r suffix2778 = some suffix2779 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_8.l.r T5_9.l.r ([8029424447130790] ++ tail) = some tail from by
      intro tail
      rfl) suffix2779
  | decide +kernel

theorem ok_root_8_8_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_0.l T3_8.r T4_8.l T5_9.l suffix2522 = some suffix2779 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_0.l T3_8.r T4_8.l T5_9.l suffix2523 = some suffix2779
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2699)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2659)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2559)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2557)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2556)
            · exact ok_root_8_8_9_b4_b0
            · exact ok_root_8_8_9_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2558)
            · exact ok_root_8_8_9_b4_b2
            · exact ok_root_8_8_9_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2625)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2592)
            · exact ok_root_8_8_9_b4_b4
            · exact ok_root_8_8_9_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2658)
            · exact ok_root_8_8_9_b4_b6
            · exact ok_root_8_8_9_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2663)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2660)
            · exact ok_root_8_8_9_b4_b8
            · exact ok_root_8_8_9_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2662)
            · exact ok_root_8_8_9_b4_b10
            · exact ok_root_8_8_9_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2697)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2696)
            · exact ok_root_8_8_9_b4_b12
            · exact ok_root_8_8_9_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2698)
            · exact ok_root_8_8_9_b4_b14
            · exact ok_root_8_8_9_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2739)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2703)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2701)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2700)
            · exact ok_root_8_8_9_b4_b16
            · exact ok_root_8_8_9_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2702)
            · exact ok_root_8_8_9_b4_b18
            · exact ok_root_8_8_9_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2737)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2736)
            · exact ok_root_8_8_9_b4_b20
            · exact ok_root_8_8_9_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2738)
            · exact ok_root_8_8_9_b4_b22
            · exact ok_root_8_8_9_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2743)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2741)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2740)
            · exact ok_root_8_8_9_b4_b24
            · exact ok_root_8_8_9_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2742)
            · exact ok_root_8_8_9_b4_b26
            · exact ok_root_8_8_9_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2777)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2776)
            · exact ok_root_8_8_9_b4_b28
            · exact ok_root_8_8_9_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2778)
            · exact ok_root_8_8_9_b4_b30
            · exact ok_root_8_8_9_b4_b31

theorem ok_root_8_8_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_0.l T3_8.r T4_8.l T5_9.r suffix2779 = some suffix2793 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_0.l T3_8.r T4_8.l T5_9.r ([0, 8116896254405678, 8029192669965470, 8274865445071910, 8090542217587910, 8099140993723574, 8389343134575498, 8196240951987270, 21, 21, 7993871336721614, 21, 8152046426008598, 8064351439891582] ++ tail) = some tail from by
      intro tail
      rfl) suffix2793
  | decide +kernel

theorem ok_root_8_8_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_0.l T3_8.r T4_8.r T5_9.l suffix2793 = some suffix2804 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_0.l T3_8.r T4_8.r T5_9.l ([0, 457954160708283518, 1159636509887433878, 385817444782714174, 853796072037510374, 9, 782134117502184370, 412487632617393710, 7743757531803094, 790930481107110974, 232958914473004246] ++ tail) = some tail from by
      intro tail
      rfl) suffix2804
  | decide +kernel

theorem ok_root_8_8_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_0.l T3_8.r T4_8.r T5_9.r suffix2804 = some suffix2805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_0.l T3_8.r T4_8.r T5_9.r ([296154015294320054] ++ tail) = some tail from by
      intro tail
      rfl) suffix2805
  | decide +kernel

theorem ok_root_8_8_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_0.r T3_8.l T4_8.l T5_9.l suffix2805 = some suffix2805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_0.r T3_8.l T4_8.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2805
  | decide +kernel

theorem ok_root_8_8_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_0.r T3_8.l T4_8.l T5_9.r suffix2805 = some suffix2805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_0.r T3_8.l T4_8.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2805
  | decide +kernel

theorem ok_root_8_8_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_0.r T3_8.l T4_8.r T5_9.l suffix2805 = some suffix2805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_0.r T3_8.l T4_8.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2805
  | decide +kernel

theorem ok_root_8_8_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_0.r T3_8.l T4_8.r T5_9.r suffix2805 = some suffix2805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_0.r T3_8.l T4_8.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2805
  | decide +kernel

theorem ok_root_8_8_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_0.r T3_8.r T4_8.l T5_9.l suffix2805 = some suffix2816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_0.r T3_8.r T4_8.l T5_9.l ([0, 1124842906808874938, 386727290655373674, 9, 800500187934087714, 386244046704569090, 287375849465871026, 8301922950810474, 737274137578203874, 215203871858838474, 773632633466927402] ++ tail) = some tail from by
      intro tail
      rfl) suffix2816
  | decide +kernel

theorem ok_root_8_8_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_0.r T3_8.r T4_8.l T5_9.r suffix2816 = some suffix2817 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_0.r T3_8.r T4_8.l T5_9.r ([206381029780270238] ++ tail) = some tail from by
      intro tail
      rfl) suffix2817
  | decide +kernel

theorem ok_root_8_8_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_0.r T3_8.r T4_8.r T5_9.l suffix2817 = some suffix2818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_0.r T3_8.r T4_8.r T5_9.l ([1525183826444856090] ++ tail) = some tail from by
      intro tail
      rfl) suffix2818
  | decide +kernel

theorem ok_root_8_8_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_0.r T3_8.r T4_8.r T5_9.r suffix2818 = some suffix2819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_0.r T3_8.r T4_8.r T5_9.r ([899473672000736342] ++ tail) = some tail from by
      intro tail
      rfl) suffix2819
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_00
