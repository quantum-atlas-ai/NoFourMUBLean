import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_03.Part009

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_2_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_5.r.v) T1_10.r T2_3.l T3_4.r T4_2.l T5_5.r suffix13314 = some suffix13318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_5.r.v) T1_10.r T2_3.l T3_4.r T4_2.l T5_5.r ([0, 753015680806154462, 581596922247115374, 1522224490698493974] ++ tail) = some tail from by
      intro tail
      rfl) suffix13318
  | decide +kernel

theorem ok_root_4_2_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_5.l.v) T1_10.r T2_3.l T3_4.r T4_2.r T5_5.l suffix13318 = some suffix13319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_5.l.v) T1_10.r T2_3.l T3_4.r T4_2.r T5_5.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix13319
  | decide +kernel

theorem ok_root_4_2_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_5.r.v) T1_10.r T2_3.l T3_4.r T4_2.r T5_5.r suffix13319 = some suffix13319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_5.r.v) T1_10.r T2_3.l T3_4.r T4_2.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13319
  | decide +kernel

theorem ok_root_4_2_5_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.l.l T4_2.l.l T5_5.l.l suffix13320 = some suffix13353 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.l.l T4_2.l.l T5_5.l.l ([0, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903] ++ tail) = some tail from by
      intro tail
      rfl) suffix13353
  | decide +kernel

theorem ok_root_4_2_5_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.l.l T4_2.l.l T5_5.l.r suffix13353 = some suffix13379 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.l.l T4_2.l.l T5_5.l.r ([0, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903] ++ tail) = some tail from by
      intro tail
      rfl) suffix13379
  | decide +kernel

theorem ok_root_4_2_5_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.l.l T4_2.l.r T5_5.l.l suffix13379 = some suffix13380 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.l.l T4_2.l.r T5_5.l.l ([3492629961641032094] ++ tail) = some tail from by
      intro tail
      rfl) suffix13380
  | decide +kernel

theorem ok_root_4_2_5_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.l.l T4_2.l.r T5_5.l.r suffix13380 = some suffix13381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.l.l T4_2.l.r T5_5.l.r ([2659614440743237442] ++ tail) = some tail from by
      intro tail
      rfl) suffix13381
  | decide +kernel

theorem ok_root_4_2_5_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.l.r T4_2.l.l T5_5.l.l suffix13381 = some suffix13414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.l.r T4_2.l.l T5_5.l.l ([0, 27, 27, 903, 903, 27, 27, 27, 27, 27, 27, 903, 903, 27, 27, 27, 27, 27, 27, 903, 903, 27, 27, 27, 27, 27, 27, 903, 903, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix13414
  | decide +kernel

theorem ok_root_4_2_5_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.l.r T4_2.l.l T5_5.l.r suffix13414 = some suffix13447 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.l.r T4_2.l.l T5_5.l.r ([0, 27, 903, 903, 903, 27, 27, 27, 903, 27, 903, 903, 903, 27, 27, 27, 903, 903, 903, 903, 903, 27, 903, 903, 903, 903, 903, 903, 903, 27, 27, 27, 903] ++ tail) = some tail from by
      intro tail
      rfl) suffix13447
  | decide +kernel

theorem ok_root_4_2_5_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.l.r T4_2.l.r T5_5.l.l suffix13447 = some suffix13471 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.l.r T4_2.l.r T5_5.l.l ([0, 903, 903, 903, 903, 4608177648709887926, 903, 903, 903, 903, 4608705260158232390, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903] ++ tail) = some tail from by
      intro tail
      rfl) suffix13471
  | decide +kernel

theorem ok_root_4_2_5_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.l.r T4_2.l.r T5_5.l.r suffix13471 = some suffix13487 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.l.r T4_2.l.r T5_5.l.r ([0, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903] ++ tail) = some tail from by
      intro tail
      rfl) suffix13487
  | decide +kernel

theorem ok_root_4_2_5_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.l.l T4_2.l.l T5_5.l.l suffix13487 = some suffix13488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.l.l T4_2.l.l T5_5.l.l ([3228848519264980398] ++ tail) = some tail from by
      intro tail
      rfl) suffix13488
  | decide +kernel

theorem ok_root_4_2_5_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.l.l T4_2.l.l T5_5.l.r suffix13488 = some suffix13509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.l.l T4_2.l.l T5_5.l.r ([0, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903] ++ tail) = some tail from by
      intro tail
      rfl) suffix13509
  | decide +kernel

theorem ok_root_4_2_5_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.l.l T4_2.l.r T5_5.l.l suffix13509 = some suffix13510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.l.l T4_2.l.r T5_5.l.l ([3255667738170535254] ++ tail) = some tail from by
      intro tail
      rfl) suffix13510
  | decide +kernel

theorem ok_root_4_2_5_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.l.l T4_2.l.r T5_5.l.r suffix13510 = some suffix13511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.l.l T4_2.l.r T5_5.l.r ([3615194631702050246] ++ tail) = some tail from by
      intro tail
      rfl) suffix13511
  | decide +kernel

theorem ok_root_4_2_5_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.l.r T4_2.l.l T5_5.l.l suffix13511 = some suffix13544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.l.r T4_2.l.l T5_5.l.l ([0, 27, 27, 903, 903, 27, 27, 27, 27, 4493813979797609426, 903, 4403698006709771234, 903, 27, 27, 21, 903, 903, 903, 903, 903, 27, 27, 903, 27, 903, 903, 903, 903, 903, 27, 903, 903] ++ tail) = some tail from by
      intro tail
      rfl) suffix13544
  | decide +kernel

theorem ok_root_4_2_5_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.l.r T4_2.l.l T5_5.l.r suffix13544 = some suffix13577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.l.r T4_2.l.l T5_5.l.r ([0, 903, 903, 903, 903, 27, 27, 27, 903, 903, 903, 903, 903, 27, 903, 903, 903, 903, 903, 903, 903, 27, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903] ++ tail) = some tail from by
      intro tail
      rfl) suffix13577
  | decide +kernel

theorem ok_root_4_2_5_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.l.r T4_2.l.r T5_5.l.l suffix13577 = some suffix13594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.l.r T4_2.l.r T5_5.l.l ([0, 903, 903, 903, 903, 903, 903, 21, 903, 903, 903, 903, 903, 903, 903, 21, 903] ++ tail) = some tail from by
      intro tail
      rfl) suffix13594
  | decide +kernel

theorem ok_root_4_2_5_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.l.r T4_2.l.r T5_5.l.r suffix13594 = some suffix13615 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.l.r T4_2.l.r T5_5.l.r ([0, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903] ++ tail) = some tail from by
      intro tail
      rfl) suffix13615
  | decide +kernel

theorem ok_root_4_2_5_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.l.l T4_2.l.l T5_5.l.l suffix13615 = some suffix13641 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.l.l T4_2.l.l T5_5.l.l ([0, 903, 903, 903, 475, 475, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 475, 475, 903, 903, 903, 475, 475, 903, 903] ++ tail) = some tail from by
      intro tail
      rfl) suffix13641
  | decide +kernel

theorem ok_root_4_2_5_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.l.l T4_2.l.l T5_5.l.r suffix13641 = some suffix13665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.l.l T4_2.l.l T5_5.l.r ([0, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 475, 903, 903, 903, 903, 903, 903, 903, 903] ++ tail) = some tail from by
      intro tail
      rfl) suffix13665
  | decide +kernel

theorem ok_root_4_2_5_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.l.l T4_2.l.r T5_5.l.l suffix13665 = some suffix13666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.l.l T4_2.l.r T5_5.l.l ([2462743949864160878] ++ tail) = some tail from by
      intro tail
      rfl) suffix13666
  | decide +kernel

theorem ok_root_4_2_5_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.l.l T4_2.l.r T5_5.l.r suffix13666 = some suffix13667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.l.l T4_2.l.r T5_5.l.r ([1795974762768977094] ++ tail) = some tail from by
      intro tail
      rfl) suffix13667
  | decide +kernel

theorem ok_root_4_2_5_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.l.r T4_2.l.l T5_5.l.l suffix13667 = some suffix13700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.l.r T4_2.l.l T5_5.l.l ([0, 475, 475, 903, 903, 27, 27, 51, 475, 475, 475, 903, 903, 27, 27, 903, 903, 475, 475, 475, 475, 51, 475, 51, 475, 475, 475, 475, 475, 475, 475, 475, 475] ++ tail) = some tail from by
      intro tail
      rfl) suffix13700
  | decide +kernel

theorem ok_root_4_2_5_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.l.r T4_2.l.l T5_5.l.r suffix13700 = some suffix13733 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.l.r T4_2.l.l T5_5.l.r ([0, 475, 903, 903, 903, 475, 903, 903, 903, 903, 903, 903, 903, 27, 903, 903, 903, 475, 475, 475, 903, 475, 475, 475, 475, 475, 903, 903, 903, 475, 475, 475, 903] ++ tail) = some tail from by
      intro tail
      rfl) suffix13733
  | decide +kernel

theorem ok_root_4_2_5_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.l.r T4_2.l.r T5_5.l.l suffix13733 = some suffix13754 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.l.r T4_2.l.r T5_5.l.l ([0, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903] ++ tail) = some tail from by
      intro tail
      rfl) suffix13754
  | decide +kernel

theorem ok_root_4_2_5_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.l.r T4_2.l.r T5_5.l.r suffix13754 = some suffix13769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.l.r T4_2.l.r T5_5.l.r ([0, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903] ++ tail) = some tail from by
      intro tail
      rfl) suffix13769
  | decide +kernel

theorem ok_root_4_2_5_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.l.l T4_2.l.l T5_5.l.l suffix13769 = some suffix13770 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.l.l T4_2.l.l T5_5.l.l ([3165366438166465910] ++ tail) = some tail from by
      intro tail
      rfl) suffix13770
  | decide +kernel

theorem ok_root_4_2_5_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.l.l T4_2.l.l T5_5.l.r suffix13770 = some suffix13791 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.l.l T4_2.l.l T5_5.l.r ([0, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903] ++ tail) = some tail from by
      intro tail
      rfl) suffix13791
  | decide +kernel

theorem ok_root_4_2_5_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.l.l T4_2.l.r T5_5.l.l suffix13791 = some suffix13792 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.l.l T4_2.l.r T5_5.l.l ([3210164939970776318] ++ tail) = some tail from by
      intro tail
      rfl) suffix13792
  | decide +kernel

theorem ok_root_4_2_5_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.l.l T4_2.l.r T5_5.l.r suffix13792 = some suffix13793 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.l.l T4_2.l.r T5_5.l.r ([2796247507563539838] ++ tail) = some tail from by
      intro tail
      rfl) suffix13793
  | decide +kernel

theorem ok_root_4_2_5_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.l.r T4_2.l.l T5_5.l.l suffix13793 = some suffix13824 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.l.r T4_2.l.l T5_5.l.l ([0, 903, 903, 903, 903, 903, 27, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 475, 475, 903, 903, 475, 475, 903, 475, 903, 903, 4501426999932180522, 903, 903, 903] ++ tail) = some tail from by
      intro tail
      rfl) suffix13824
  | decide +kernel

theorem ok_root_4_2_5_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.l.r T4_2.l.l T5_5.l.r suffix13824 = some suffix13857 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.l.r T4_2.l.l T5_5.l.r ([0, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 475, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903] ++ tail) = some tail from by
      intro tail
      rfl) suffix13857
  | decide +kernel

theorem ok_root_4_2_5_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.l.r T4_2.l.r T5_5.l.l suffix13857 = some suffix13871 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.l.r T4_2.l.r T5_5.l.l ([0, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903] ++ tail) = some tail from by
      intro tail
      rfl) suffix13871
  | decide +kernel

theorem ok_root_4_2_5_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.l.r T4_2.l.r T5_5.l.r suffix13871 = some suffix13896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.l.r T4_2.l.r T5_5.l.r ([0, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903] ++ tail) = some tail from by
      intro tail
      rfl) suffix13896
  | decide +kernel

theorem ok_root_4_2_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.l.v).add T4_2.l.v).add T5_5.l.v) T1_10.r T2_3.r T3_4.l T4_2.l T5_5.l suffix13319 = some suffix13896 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_3.r T3_4.l T4_2.l T5_5.l suffix13320 = some suffix13896
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13615)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13487)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13381)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13379)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13353)
            · exact ok_root_4_2_5_b24_b0
            · exact ok_root_4_2_5_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13380)
            · exact ok_root_4_2_5_b24_b2
            · exact ok_root_4_2_5_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13447)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13414)
            · exact ok_root_4_2_5_b24_b4
            · exact ok_root_4_2_5_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13471)
            · exact ok_root_4_2_5_b24_b6
            · exact ok_root_4_2_5_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13511)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13488)
            · exact ok_root_4_2_5_b24_b8
            · exact ok_root_4_2_5_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13510)
            · exact ok_root_4_2_5_b24_b10
            · exact ok_root_4_2_5_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13577)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13544)
            · exact ok_root_4_2_5_b24_b12
            · exact ok_root_4_2_5_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13594)
            · exact ok_root_4_2_5_b24_b14
            · exact ok_root_4_2_5_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13769)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13667)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13665)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13641)
            · exact ok_root_4_2_5_b24_b16
            · exact ok_root_4_2_5_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13666)
            · exact ok_root_4_2_5_b24_b18
            · exact ok_root_4_2_5_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13733)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13700)
            · exact ok_root_4_2_5_b24_b20
            · exact ok_root_4_2_5_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13754)
            · exact ok_root_4_2_5_b24_b22
            · exact ok_root_4_2_5_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13793)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13791)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13770)
            · exact ok_root_4_2_5_b24_b24
            · exact ok_root_4_2_5_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13792)
            · exact ok_root_4_2_5_b24_b26
            · exact ok_root_4_2_5_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13857)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13824)
            · exact ok_root_4_2_5_b24_b28
            · exact ok_root_4_2_5_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13871)
            · exact ok_root_4_2_5_b24_b30
            · exact ok_root_4_2_5_b24_b31

theorem ok_root_4_2_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.l.v).add T4_2.l.v).add T5_5.r.v) T1_10.r T2_3.r T3_4.l T4_2.l T5_5.r suffix13896 = some suffix14015 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.l.v).add T4_2.l.v).add T5_5.r.v) T1_10.r T2_3.r T3_4.l T4_2.l T5_5.r ([0, 1962190478694675646, 0, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 2461074372312429730, 2652427890787873322, 2327443911580273346, 0, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 2236797120280842246, 3520722054183162198, 0, 903, 903, 903, 903, 0, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 6803104980669898, 0, 2043891717928645874, 1768957319346910190, 2129408037623532482, 0, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 1434355320670384214, 0, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 1821594253172666830] ++ tail) = some tail from by
      intro tail
      rfl) suffix14015
  | decide +kernel

theorem ok_root_4_2_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_5.l.v) T1_10.r T2_3.r T3_4.l T4_2.r T5_5.l suffix14015 = some suffix14020 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_5.l.v) T1_10.r T2_3.r T3_4.l T4_2.r T5_5.l ([0, 3727397972114877210, 4466005131315423578, 4610582516824106738, 3771720713752283034] ++ tail) = some tail from by
      intro tail
      rfl) suffix14020
  | decide +kernel

theorem ok_root_4_2_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_5.r.v) T1_10.r T2_3.r T3_4.l T4_2.r T5_5.r suffix14020 = some suffix14022 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_5.r.v) T1_10.r T2_3.r T3_4.l T4_2.r T5_5.r ([0, 3127715621614122146] ++ tail) = some tail from by
      intro tail
      rfl) suffix14022
  | decide +kernel

theorem ok_root_4_2_5_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.r.l T4_2.l.l T5_5.l.l suffix14023 = some suffix14056 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.r.l T4_2.l.l T5_5.l.l ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix14056
  | decide +kernel

theorem ok_root_4_2_5_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.r.l T4_2.l.l T5_5.l.r suffix14056 = some suffix14089 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.r.l T4_2.l.l T5_5.l.r ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 903, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix14089
  | decide +kernel

theorem ok_root_4_2_5_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.r.l T4_2.l.r T5_5.l.l suffix14089 = some suffix14122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.r.l T4_2.l.r T5_5.l.l ([0, 903, 903, 4607927420106385070, 903, 3458999959630963062, 27, 3490463541421752734, 3026470072587346062, 903, 27, 4608446166629111414, 903, 27, 27, 21, 3526659429848391942, 51, 903, 4607544304833906626, 903, 51, 903, 3395861475068600878, 903, 903, 903, 4608186261108479822, 903, 3769976559891415638, 27, 3805952528812663438, 903] ++ tail) = some tail from by
      intro tail
      rfl) suffix14122
  | decide +kernel

theorem ok_root_4_2_5_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.r.l T4_2.l.r T5_5.l.r suffix14122 = some suffix14144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.r.l T4_2.l.r T5_5.l.r ([0, 903, 903, 903, 903, 903, 27, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 27, 903, 903, 903] ++ tail) = some tail from by
      intro tail
      rfl) suffix14144
  | decide +kernel

theorem ok_root_4_2_5_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.r.r T4_2.l.l T5_5.l.l suffix14144 = some suffix14145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.r.r T4_2.l.l T5_5.l.l ([3571484491688501262] ++ tail) = some tail from by
      intro tail
      rfl) suffix14145
  | decide +kernel

theorem ok_root_4_2_5_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.r.r T4_2.l.l T5_5.l.r suffix14145 = some suffix14146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.r.r T4_2.l.l T5_5.l.r ([2972928253975379974] ++ tail) = some tail from by
      intro tail
      rfl) suffix14146
  | decide +kernel

theorem ok_root_4_2_5_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.r.r T4_2.l.r T5_5.l.l suffix14146 = some suffix14147 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.r.r T4_2.l.r T5_5.l.l ([3580368442444398814] ++ tail) = some tail from by
      intro tail
      rfl) suffix14147
  | decide +kernel

theorem ok_root_4_2_5_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.r.r T4_2.l.r T5_5.l.r suffix14147 = some suffix14148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.r.r T4_2.l.r T5_5.l.r ([3089740317846331398] ++ tail) = some tail from by
      intro tail
      rfl) suffix14148
  | decide +kernel

theorem ok_root_4_2_5_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.r.l T4_2.l.l T5_5.l.l suffix14148 = some suffix14180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.r.l T4_2.l.l T5_5.l.l ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 21, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix14180
  | decide +kernel

theorem ok_root_4_2_5_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.r.l T4_2.l.l T5_5.l.r suffix14180 = some suffix14213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.r.l T4_2.l.l T5_5.l.r ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 903, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 903, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix14213
  | decide +kernel

theorem ok_root_4_2_5_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.r.l T4_2.l.r T5_5.l.l suffix14213 = some suffix14236 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.r.l T4_2.l.r T5_5.l.l ([0, 21, 903, 21, 903, 21, 27, 21, 903, 21, 903, 903, 21, 903, 21, 27, 21, 903, 21, 903, 903, 903, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix14236
  | decide +kernel

theorem ok_root_4_2_5_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.r.l T4_2.l.r T5_5.l.r suffix14236 = some suffix14265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.r.l T4_2.l.r T5_5.l.r ([0, 903, 903, 903, 27, 903, 903, 903, 903, 903, 903, 903, 21, 903, 903, 903, 903, 27, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903] ++ tail) = some tail from by
      intro tail
      rfl) suffix14265
  | decide +kernel

theorem ok_root_4_2_5_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.r.r T4_2.l.l T5_5.l.l suffix14265 = some suffix14266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.r.r T4_2.l.l T5_5.l.l ([4031308621020307462] ++ tail) = some tail from by
      intro tail
      rfl) suffix14266
  | decide +kernel

theorem ok_root_4_2_5_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.r.r T4_2.l.l T5_5.l.r suffix14266 = some suffix14267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.r.r T4_2.l.l T5_5.l.r ([3432655669233647622] ++ tail) = some tail from by
      intro tail
      rfl) suffix14267
  | decide +kernel

theorem ok_root_4_2_5_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.r.r T4_2.l.r T5_5.l.l suffix14267 = some suffix14268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.r.r T4_2.l.r T5_5.l.l ([4067099820448645214] ++ tail) = some tail from by
      intro tail
      rfl) suffix14268
  | decide +kernel

theorem ok_root_4_2_5_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.r.r T4_2.l.r T5_5.l.r suffix14268 = some suffix14269 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.r.r T4_2.l.r T5_5.l.r ([3526984893561643014] ++ tail) = some tail from by
      intro tail
      rfl) suffix14269
  | decide +kernel

theorem ok_root_4_2_5_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.r.l T4_2.l.l T5_5.l.l suffix14269 = some suffix14302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.r.l T4_2.l.l T5_5.l.l ([0, 27, 27, 51, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 51, 51, 51, 51, 51, 51, 51, 51, 51, 475, 51, 475, 51, 27, 51, 51] ++ tail) = some tail from by
      intro tail
      rfl) suffix14302
  | decide +kernel

theorem ok_root_4_2_5_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.r.l T4_2.l.l T5_5.l.r suffix14302 = some suffix14335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.r.l T4_2.l.l T5_5.l.r ([0, 27, 903, 903, 903, 27, 27, 27, 903, 27, 27, 27, 903, 27, 27, 27, 27, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 27, 475, 475, 475] ++ tail) = some tail from by
      intro tail
      rfl) suffix14335
  | decide +kernel

theorem ok_root_4_2_5_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.r.l T4_2.l.r T5_5.l.l suffix14335 = some suffix14365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.r.l T4_2.l.r T5_5.l.l ([0, 51, 903, 4121128860852943118, 903, 51, 51, 51, 903, 903, 903, 903, 903, 51, 903, 3715854070676824846, 903, 51, 51, 903, 51, 51, 51, 51, 903, 903, 51, 51, 51, 903] ++ tail) = some tail from by
      intro tail
      rfl) suffix14365
  | decide +kernel

theorem ok_root_4_2_5_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.r.l T4_2.l.r T5_5.l.r suffix14365 = some suffix14392 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.r.l T4_2.l.r T5_5.l.r ([0, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903] ++ tail) = some tail from by
      intro tail
      rfl) suffix14392
  | decide +kernel

theorem ok_root_4_2_5_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.r.r T4_2.l.l T5_5.l.l suffix14392 = some suffix14393 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.r.r T4_2.l.l T5_5.l.l ([3278706243386663382] ++ tail) = some tail from by
      intro tail
      rfl) suffix14393
  | decide +kernel

theorem ok_root_4_2_5_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.r.r T4_2.l.l T5_5.l.r suffix14393 = some suffix14394 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.r.r T4_2.l.l T5_5.l.r ([2801369075667750998] ++ tail) = some tail from by
      intro tail
      rfl) suffix14394
  | decide +kernel

theorem ok_root_4_2_5_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.r.r T4_2.l.r T5_5.l.l suffix14394 = some suffix14395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.r.r T4_2.l.r T5_5.l.l ([3278627001105908382] ++ tail) = some tail from by
      intro tail
      rfl) suffix14395
  | decide +kernel

theorem ok_root_4_2_5_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.r.r T4_2.l.r T5_5.l.r suffix14395 = some suffix14396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.r.r T4_2.l.r T5_5.l.r ([2891317819741376798] ++ tail) = some tail from by
      intro tail
      rfl) suffix14396
  | decide +kernel

theorem ok_root_4_2_5_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.r.l T4_2.l.l T5_5.l.l suffix14396 = some suffix14429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.r.l T4_2.l.l T5_5.l.l ([0, 27, 27, 903, 27, 27, 27, 27, 27, 4608713565746128090, 27, 903, 903, 27, 27, 4310900392009966398, 27, 475, 475, 475, 475, 475, 27, 3968380744473846638, 475, 4608669404976317746, 903, 4608590180018046298, 903, 4283931489199473558, 903, 4265846704766018486, 903] ++ tail) = some tail from by
      intro tail
      rfl) suffix14429
  | decide +kernel

theorem ok_root_4_2_5_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.r.l T4_2.l.l T5_5.l.r suffix14429 = some suffix14462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.r.l T4_2.l.l T5_5.l.r ([0, 27, 27, 27, 903, 27, 27, 27, 27, 27, 903, 903, 903, 27, 27, 27, 27, 475, 475, 475, 903, 27, 475, 475, 903, 903, 903, 903, 903, 903, 903, 903, 903] ++ tail) = some tail from by
      intro tail
      rfl) suffix14462
  | decide +kernel

theorem ok_root_4_2_5_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.r.l T4_2.l.r T5_5.l.l suffix14462 = some suffix14489 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.r.l T4_2.l.r T5_5.l.l ([0, 903, 903, 4608260463994086658, 903, 4031396015014478630, 903, 4058373572184081238, 903, 4608616679840449850, 903, 903, 21, 903, 903, 903, 903, 903, 3968319137462993822, 903, 903, 4608554918311445906, 903, 903, 4256777889910498270, 903, 903] ++ tail) = some tail from by
      intro tail
      rfl) suffix14489
  | decide +kernel

theorem ok_root_4_2_5_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.r.l T4_2.l.r T5_5.l.r suffix14489 = some suffix14522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.r.l T4_2.l.r T5_5.l.r ([0, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903] ++ tail) = some tail from by
      intro tail
      rfl) suffix14522
  | decide +kernel

theorem ok_root_4_2_5_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.r.r T4_2.l.l T5_5.l.l suffix14522 = some suffix14523 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.r.r T4_2.l.l T5_5.l.l ([3743007575476863422] ++ tail) = some tail from by
      intro tail
      rfl) suffix14523
  | decide +kernel

theorem ok_root_4_2_5_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.r.r T4_2.l.l T5_5.l.r suffix14523 = some suffix14524 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.r.r T4_2.l.l T5_5.l.r ([3378233984393314358] ++ tail) = some tail from by
      intro tail
      rfl) suffix14524
  | decide +kernel

theorem ok_root_4_2_5_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.r.r T4_2.l.r T5_5.l.l suffix14524 = some suffix14525 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.r.r T4_2.l.r T5_5.l.l ([3769800397513261590] ++ tail) = some tail from by
      intro tail
      rfl) suffix14525
  | decide +kernel

theorem ok_root_4_2_5_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.r.r T4_2.l.r T5_5.l.r suffix14525 = some suffix14526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.r.r T4_2.l.r T5_5.l.r ([3432065996379922590] ++ tail) = some tail from by
      intro tail
      rfl) suffix14526
  | decide +kernel

theorem ok_root_4_2_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.r.v).add T4_2.l.v).add T5_5.l.v) T1_10.r T2_3.r T3_4.r T4_2.l T5_5.l suffix14022 = some suffix14526 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_3.r T3_4.r T4_2.l T5_5.l suffix14023 = some suffix14526
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14269)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14148)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14144)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14089)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14056)
            · exact ok_root_4_2_5_b28_b0
            · exact ok_root_4_2_5_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14122)
            · exact ok_root_4_2_5_b28_b2
            · exact ok_root_4_2_5_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14146)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14145)
            · exact ok_root_4_2_5_b28_b4
            · exact ok_root_4_2_5_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14147)
            · exact ok_root_4_2_5_b28_b6
            · exact ok_root_4_2_5_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14265)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14213)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14180)
            · exact ok_root_4_2_5_b28_b8
            · exact ok_root_4_2_5_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14236)
            · exact ok_root_4_2_5_b28_b10
            · exact ok_root_4_2_5_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14267)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14266)
            · exact ok_root_4_2_5_b28_b12
            · exact ok_root_4_2_5_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14268)
            · exact ok_root_4_2_5_b28_b14
            · exact ok_root_4_2_5_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14396)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14392)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14302)
            · exact ok_root_4_2_5_b28_b16
            · exact ok_root_4_2_5_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14365)
            · exact ok_root_4_2_5_b28_b18
            · exact ok_root_4_2_5_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14394)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14393)
            · exact ok_root_4_2_5_b28_b20
            · exact ok_root_4_2_5_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14395)
            · exact ok_root_4_2_5_b28_b22
            · exact ok_root_4_2_5_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14522)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14462)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14429)
            · exact ok_root_4_2_5_b28_b24
            · exact ok_root_4_2_5_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14489)
            · exact ok_root_4_2_5_b28_b26
            · exact ok_root_4_2_5_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14524)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14523)
            · exact ok_root_4_2_5_b28_b28
            · exact ok_root_4_2_5_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14525)
            · exact ok_root_4_2_5_b28_b30
            · exact ok_root_4_2_5_b28_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_03
