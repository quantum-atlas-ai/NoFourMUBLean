import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_08.Part005

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_10_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.l.v).add T4_10.r.v).add T5_6.l.v) T1_1.r T2_8.r T3_7.l T4_10.r T5_6.l suffix7517 = some suffix7517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.l.v).add T4_10.r.v).add T5_6.l.v) T1_1.r T2_8.r T3_7.l T4_10.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7517
  | decide +kernel

theorem ok_root_7_10_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.l.v).add T4_10.r.v).add T5_6.r.v) T1_1.r T2_8.r T3_7.l T4_10.r T5_6.r suffix7517 = some suffix7532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.l.v).add T4_10.r.v).add T5_6.r.v) T1_1.r T2_8.r T3_7.l T4_10.r T5_6.r ([0, 3074335431955070982, 0, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 1867757708566691846, 3200392472640270750] ++ tail) = some tail from by
      intro tail
      rfl) suffix7532
  | decide +kernel

theorem ok_root_7_10_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.r.v).add T4_10.l.v).add T5_6.l.v) T1_1.r T2_8.r T3_7.r T4_10.l T5_6.l suffix7532 = some suffix7533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.r.v).add T4_10.l.v).add T5_6.l.v) T1_1.r T2_8.r T3_7.r T4_10.l T5_6.l ([3877964315509350942] ++ tail) = some tail from by
      intro tail
      rfl) suffix7533
  | decide +kernel

theorem ok_root_7_10_6_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.r.l T2_8.r.l T3_7.r.l T4_10.l.l T5_6.r.l suffix7534 = some suffix7554 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.r.l T2_8.r.l T3_7.r.l T4_10.l.l T5_6.r.l ([0, 3950571475852859234, 487, 3932733042086385378, 151, 3143520355545955202, 487, 3170542047790963578, 487, 487, 487, 487, 487, 3841904731962357602, 3743150995484669610, 2792239271208926106, 2792239365698124682, 487, 17, 3170542004858125138] ++ tail) = some tail from by
      intro tail
      rfl) suffix7554
  | decide +kernel

theorem ok_root_7_10_6_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.r.l T2_8.r.l T3_7.r.l T4_10.l.l T5_6.r.r suffix7554 = some suffix7587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.r.l T2_8.r.l T3_7.r.l T4_10.l.l T5_6.r.r ([0, 487, 487, 151, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487] ++ tail) = some tail from by
      intro tail
      rfl) suffix7587
  | decide +kernel

theorem ok_root_7_10_6_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.r.l T2_8.r.l T3_7.r.l T4_10.l.r T5_6.r.l suffix7587 = some suffix7606 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.r.l T2_8.r.l T3_7.r.l T4_10.l.r T5_6.r.l ([0, 151, 151, 151, 151, 139, 139, 139, 151, 151, 151, 151, 3635346079329072650, 151, 2783232269530913658, 151, 3896669077933922010, 3215578121382402882, 151] ++ tail) = some tail from by
      intro tail
      rfl) suffix7606
  | decide +kernel

theorem ok_root_7_10_6_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.r.l T2_8.r.l T3_7.r.l T4_10.l.r T5_6.r.r suffix7606 = some suffix7639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.r.l T2_8.r.l T3_7.r.l T4_10.l.r T5_6.r.r ([0, 151, 151, 151, 151, 151, 151, 139, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 487, 151, 151, 2391420167732293778, 487, 151, 151, 487, 487, 151, 151, 487, 487, 151, 151] ++ tail) = some tail from by
      intro tail
      rfl) suffix7639
  | decide +kernel

theorem ok_root_7_10_6_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.r.l T2_8.r.l T3_7.r.r T4_10.l.l T5_6.r.l suffix7639 = some suffix7640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.r.l T2_8.r.l T3_7.r.r T4_10.l.l T5_6.r.l ([2495001481104903026] ++ tail) = some tail from by
      intro tail
      rfl) suffix7640
  | decide +kernel

theorem ok_root_7_10_6_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.r.l T2_8.r.l T3_7.r.r T4_10.l.l T5_6.r.r suffix7640 = some suffix7672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.r.l T2_8.r.l T3_7.r.r T4_10.l.l T5_6.r.r ([0, 487, 487, 487, 487, 1203, 1203, 139, 1203, 487, 487, 487, 487, 1203, 487, 17, 487, 17, 1203, 2287835580594408646, 487, 17, 1203, 17, 1203, 17, 487, 487, 487, 1203, 17, 1203] ++ tail) = some tail from by
      intro tail
      rfl) suffix7672
  | decide +kernel

theorem ok_root_7_10_6_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.r.l T2_8.r.l T3_7.r.r T4_10.l.r T5_6.r.l suffix7672 = some suffix7673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.r.l T2_8.r.l T3_7.r.r T4_10.l.r T5_6.r.l ([2404929643251641234] ++ tail) = some tail from by
      intro tail
      rfl) suffix7673
  | decide +kernel

theorem ok_root_7_10_6_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.r.l T2_8.r.l T3_7.r.r T4_10.l.r T5_6.r.r suffix7673 = some suffix7706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.r.l T2_8.r.l T3_7.r.r T4_10.l.r T5_6.r.r ([0, 139, 139, 139, 139, 139, 139, 139, 139, 151, 151, 139, 151, 139, 487, 139, 139, 2242799618688806110, 1972583383491407158, 139, 151, 139, 1999604912510995822, 139, 139, 2558051824423615630, 487, 151, 151, 17, 2242799472693513502, 139, 2215777900699069750] ++ tail) = some tail from by
      intro tail
      rfl) suffix7706
  | decide +kernel

theorem ok_root_7_10_6_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.r.l T2_8.r.r T3_7.r.l T4_10.l.l T5_6.r.l suffix7706 = some suffix7707 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.r.l T2_8.r.r T3_7.r.l T4_10.l.l T5_6.r.l ([3814557558706845874] ++ tail) = some tail from by
      intro tail
      rfl) suffix7707
  | decide +kernel

theorem ok_root_7_10_6_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.r.l T2_8.r.r T3_7.r.l T4_10.l.l T5_6.r.r suffix7707 = some suffix7734 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.r.l T2_8.r.r T3_7.r.l T4_10.l.l T5_6.r.r ([0, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487] ++ tail) = some tail from by
      intro tail
      rfl) suffix7734
  | decide +kernel

theorem ok_root_7_10_6_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.r.l T2_8.r.r T3_7.r.l T4_10.l.r T5_6.r.l suffix7734 = some suffix7735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.r.l T2_8.r.r T3_7.r.l T4_10.l.r T5_6.r.l ([3553814921709885506] ++ tail) = some tail from by
      intro tail
      rfl) suffix7735
  | decide +kernel

theorem ok_root_7_10_6_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.r.l T2_8.r.r T3_7.r.l T4_10.l.r T5_6.r.r suffix7735 = some suffix7766 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.r.l T2_8.r.r T3_7.r.l T4_10.l.r T5_6.r.r ([0, 151, 151, 151, 151, 151, 151, 151, 151, 487, 487, 151, 151, 487, 487, 151, 151, 487, 487, 151, 151, 487, 487, 151, 151, 487, 487, 487, 487, 487, 487] ++ tail) = some tail from by
      intro tail
      rfl) suffix7766
  | decide +kernel

theorem ok_root_7_10_6_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.r.l T2_8.r.r T3_7.r.r T4_10.l.l T5_6.r.l suffix7766 = some suffix7767 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.r.l T2_8.r.r T3_7.r.r T4_10.l.l T5_6.r.l ([2810253686843824994] ++ tail) = some tail from by
      intro tail
      rfl) suffix7767
  | decide +kernel

theorem ok_root_7_10_6_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.r.l T2_8.r.r T3_7.r.r T4_10.l.l T5_6.r.r suffix7767 = some suffix7768 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.r.l T2_8.r.r T3_7.r.r T4_10.l.l T5_6.r.r ([2603087872111340466] ++ tail) = some tail from by
      intro tail
      rfl) suffix7768
  | decide +kernel

theorem ok_root_7_10_6_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.r.l T2_8.r.r T3_7.r.r T4_10.l.r T5_6.r.l suffix7768 = some suffix7769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.r.l T2_8.r.r T3_7.r.r T4_10.l.r T5_6.r.l ([2801246668040371082] ++ tail) = some tail from by
      intro tail
      rfl) suffix7769
  | decide +kernel

theorem ok_root_7_10_6_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.r.l T2_8.r.r T3_7.r.r T4_10.l.r T5_6.r.r suffix7769 = some suffix7770 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.r.l T2_8.r.r T3_7.r.r T4_10.l.r T5_6.r.r ([2531030458545707994] ++ tail) = some tail from by
      intro tail
      rfl) suffix7770
  | decide +kernel

theorem ok_root_7_10_6_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.r.r T2_8.r.l T3_7.r.l T4_10.l.l T5_6.r.l suffix7770 = some suffix7771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.r.r T2_8.r.l T3_7.r.l T4_10.l.l T5_6.r.l ([2657131793409861642] ++ tail) = some tail from by
      intro tail
      rfl) suffix7771
  | decide +kernel

theorem ok_root_7_10_6_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.r.r T2_8.r.l T3_7.r.l T4_10.l.l T5_6.r.r suffix7771 = some suffix7792 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.r.r T2_8.r.l T3_7.r.l T4_10.l.l T5_6.r.r ([0, 3080470527589955562, 2355391141382791790, 3089504527432111818, 1927548911629649626, 17, 2585073988341531730, 2359893483802840002, 2139218016530952998, 3823564869588867098, 487, 3733862321387411282, 487, 17, 487, 2801246539191491442, 487, 1711375803215939530, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix7792
  | decide +kernel

theorem ok_root_7_10_6_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.r.r T2_8.r.l T3_7.r.l T4_10.l.r T5_6.r.l suffix7792 = some suffix7793 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.r.r T2_8.r.l T3_7.r.l T4_10.l.r T5_6.r.l ([2504009809969555290] ++ tail) = some tail from by
      intro tail
      rfl) suffix7793
  | decide +kernel

theorem ok_root_7_10_6_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.r.r T2_8.r.l T3_7.r.l T4_10.l.r T5_6.r.r suffix7793 = some suffix7810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.r.r T2_8.r.l T3_7.r.l T4_10.l.r T5_6.r.r ([0, 2909800346845918690, 1143, 1143, 2305850382780418994, 1562757763081118090, 2233792891846839194, 1143, 3626083793485715114, 487, 1143, 2801246650860551010, 487, 2801246775414512450, 1143, 1756410893427256326, 2323864781281528730] ++ tail) = some tail from by
      intro tail
      rfl) suffix7810
  | decide +kernel

theorem ok_root_7_10_6_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.r.r T2_8.r.l T3_7.r.r T4_10.l.l T5_6.r.l suffix7810 = some suffix7811 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.r.r T2_8.r.l T3_7.r.r T4_10.l.l T5_6.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix7811
  | decide +kernel

theorem ok_root_7_10_6_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.r.r T2_8.r.l T3_7.r.r T4_10.l.l T5_6.r.r suffix7811 = some suffix7812 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.r.r T2_8.r.l T3_7.r.r T4_10.l.l T5_6.r.r ([2098684516403768178] ++ tail) = some tail from by
      intro tail
      rfl) suffix7812
  | decide +kernel

theorem ok_root_7_10_6_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.r.r T2_8.r.l T3_7.r.r T4_10.l.r T5_6.r.l suffix7812 = some suffix7813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.r.r T2_8.r.l T3_7.r.r T4_10.l.r T5_6.r.l ([2233792831608507186] ++ tail) = some tail from by
      intro tail
      rfl) suffix7813
  | decide +kernel

theorem ok_root_7_10_6_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.r.r T2_8.r.l T3_7.r.r T4_10.l.r T5_6.r.r suffix7813 = some suffix7814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.r.r T2_8.r.l T3_7.r.r T4_10.l.r T5_6.r.r ([1918540668840086426] ++ tail) = some tail from by
      intro tail
      rfl) suffix7814
  | decide +kernel

theorem ok_root_7_10_6_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.r.r T2_8.r.r T3_7.r.l T4_10.l.l T5_6.r.l suffix7814 = some suffix7814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.r.r T2_8.r.r T3_7.r.l T4_10.l.l T5_6.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7814
  | decide +kernel

theorem ok_root_7_10_6_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.r.r T2_8.r.r T3_7.r.l T4_10.l.l T5_6.r.r suffix7814 = some suffix7815 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.r.r T2_8.r.r T3_7.r.l T4_10.l.l T5_6.r.r ([2828268630554462442] ++ tail) = some tail from by
      intro tail
      rfl) suffix7815
  | decide +kernel

theorem ok_root_7_10_6_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.r.r T2_8.r.r T3_7.r.l T4_10.l.r T5_6.r.l suffix7815 = some suffix7815 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.r.r T2_8.r.r T3_7.r.l T4_10.l.r T5_6.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7815
  | decide +kernel

theorem ok_root_7_10_6_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.r.r T2_8.r.r T3_7.r.l T4_10.l.r T5_6.r.r suffix7815 = some suffix7816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.r.r T2_8.r.r T3_7.r.l T4_10.l.r T5_6.r.r ([2675146638536718466] ++ tail) = some tail from by
      intro tail
      rfl) suffix7816
  | decide +kernel

theorem ok_root_7_10_6_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.r.r T2_8.r.r T3_7.r.r T4_10.l.l T5_6.r.l suffix7816 = some suffix7816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.r.r T2_8.r.r T3_7.r.r T4_10.l.l T5_6.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7816
  | decide +kernel

theorem ok_root_7_10_6_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.r.r T2_8.r.r T3_7.r.r T4_10.l.l T5_6.r.r suffix7816 = some suffix7817 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.r.r T2_8.r.r T3_7.r.r T4_10.l.l T5_6.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix7817
  | decide +kernel

theorem ok_root_7_10_6_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.r.r T2_8.r.r T3_7.r.r T4_10.l.r T5_6.r.l suffix7817 = some suffix7817 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.r.r T2_8.r.r T3_7.r.r T4_10.l.r T5_6.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7817
  | decide +kernel

theorem ok_root_7_10_6_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.r.r T2_8.r.r T3_7.r.r T4_10.l.r T5_6.r.r suffix7817 = some suffix7818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.r.r T2_8.r.r T3_7.r.r T4_10.l.r T5_6.r.r ([2341879248409881458] ++ tail) = some tail from by
      intro tail
      rfl) suffix7818
  | decide +kernel

theorem ok_root_7_10_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.r.v).add T4_10.l.v).add T5_6.r.v) T1_1.r T2_8.r T3_7.r T4_10.l T5_6.r suffix7533 = some suffix7818 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.r T2_8.r T3_7.r T4_10.l T5_6.r suffix7534 = some suffix7818
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7770)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7706)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7639)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7587)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7554)
            · exact ok_root_7_10_6_b29_b0
            · exact ok_root_7_10_6_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7606)
            · exact ok_root_7_10_6_b29_b2
            · exact ok_root_7_10_6_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7672)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7640)
            · exact ok_root_7_10_6_b29_b4
            · exact ok_root_7_10_6_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7673)
            · exact ok_root_7_10_6_b29_b6
            · exact ok_root_7_10_6_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7766)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7734)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7707)
            · exact ok_root_7_10_6_b29_b8
            · exact ok_root_7_10_6_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7735)
            · exact ok_root_7_10_6_b29_b10
            · exact ok_root_7_10_6_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7768)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7767)
            · exact ok_root_7_10_6_b29_b12
            · exact ok_root_7_10_6_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7769)
            · exact ok_root_7_10_6_b29_b14
            · exact ok_root_7_10_6_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7814)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7810)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7792)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7771)
            · exact ok_root_7_10_6_b29_b16
            · exact ok_root_7_10_6_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7793)
            · exact ok_root_7_10_6_b29_b18
            · exact ok_root_7_10_6_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7812)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7811)
            · exact ok_root_7_10_6_b29_b20
            · exact ok_root_7_10_6_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7813)
            · exact ok_root_7_10_6_b29_b22
            · exact ok_root_7_10_6_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7816)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7815)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7814)
            · exact ok_root_7_10_6_b29_b24
            · exact ok_root_7_10_6_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7815)
            · exact ok_root_7_10_6_b29_b26
            · exact ok_root_7_10_6_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7817)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7816)
            · exact ok_root_7_10_6_b29_b28
            · exact ok_root_7_10_6_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7817)
            · exact ok_root_7_10_6_b29_b30
            · exact ok_root_7_10_6_b29_b31

theorem ok_root_7_10_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.r.v).add T4_10.r.v).add T5_6.l.v) T1_1.r T2_8.r T3_7.r T4_10.r T5_6.l suffix7818 = some suffix7819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.r.v).add T4_10.r.v).add T5_6.l.v) T1_1.r T2_8.r T3_7.r T4_10.r T5_6.l ([2954625238014375442] ++ tail) = some tail from by
      intro tail
      rfl) suffix7819
  | decide +kernel

theorem ok_root_7_10_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.r.v).add T4_10.r.v).add T5_6.r.v) T1_1.r T2_8.r T3_7.r T4_10.r T5_6.r suffix7819 = some suffix7922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.r.v).add T4_10.r.v).add T5_6.r.v) T1_1.r T2_8.r T3_7.r T4_10.r T5_6.r ([0, 2756721940386715370, 0, 151, 151, 151, 151, 139, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 1015556875540820466, 2314857839758089138, 0, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 151, 139, 139, 139, 139, 139, 139, 151, 139, 139, 139, 151, 151, 151, 151, 139, 139, 139, 0, 151, 151, 139, 151, 3324544688358168546, 0, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 2640059358435645442, 2792239679305833394, 2431951464412470278, 2341879733975170102, 1197966150430590834, 1702368058617179066, 2423103724240746506, 2215778647905774474, 2080670886818372522] ++ tail) = some tail from by
      intro tail
      rfl) suffix7922
  | decide +kernel

theorem ok_root_7_10_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_8.v).add T3_7.v).add T4_10.v).add T5_6.v) T1_1 T2_8 T3_7 T4_10 T5_6 suffix3229 = some suffix7922 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_8 T3_7 T4_10 T5_6 suffix3230 = some suffix7922
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6952)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5429)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4019)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3877)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3362)
            · exact ok_root_7_10_6_b0
            · exact ok_root_7_10_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3880)
            · exact ok_root_7_10_6_b2
            · exact ok_root_7_10_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5158)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4252)
            · exact ok_root_7_10_6_b4
            · exact ok_root_7_10_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5171)
            · exact ok_root_7_10_6_b6
            · exact ok_root_7_10_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5987)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5837)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5436)
            · exact ok_root_7_10_6_b8
            · exact ok_root_7_10_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5838)
            · exact ok_root_7_10_6_b10
            · exact ok_root_7_10_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6596)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5996)
            · exact ok_root_7_10_6_b12
            · exact ok_root_7_10_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6601)
            · exact ok_root_7_10_6_b14
            · exact ok_root_7_10_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7402)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7084)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7075)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6955)
            · exact ok_root_7_10_6_b16
            · exact ok_root_7_10_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7075)
            · exact ok_root_7_10_6_b18
            · exact ok_root_7_10_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7366)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7091)
            · exact ok_root_7_10_6_b20
            · exact ok_root_7_10_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7367)
            · exact ok_root_7_10_6_b22
            · exact ok_root_7_10_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7532)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7517)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7403)
            · exact ok_root_7_10_6_b24
            · exact ok_root_7_10_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7517)
            · exact ok_root_7_10_6_b26
            · exact ok_root_7_10_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7818)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7533)
            · exact ok_root_7_10_6_b28
            · exact ok_root_7_10_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7819)
            · exact ok_root_7_10_6_b30
            · exact ok_root_7_10_6_b31

theorem ok_root_7_10_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.l.v).add T4_10.l.v).add T5_7.l.v) T1_1.l T2_8.l T3_7.l T4_10.l T5_7.l suffix7923 = some suffix8080 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.l.v).add T4_10.l.v).add T5_7.l.v) T1_1.l T2_8.l T3_7.l T4_10.l T5_7.l ([0, 1896012411689308974, 1499695730677879558, 1391520257964766522, 927306251459622826, 846567274453136698, 395811307409897418, 2364387219175838486, 1787926054639826122, 2013106543040582358, 1310544571791938746, 0, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 487, 487, 43, 43, 487, 487, 43, 43, 43, 487, 43, 43, 487, 487, 43, 43, 1229408271756949290, 0, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 576333721485965130, 1616789569867157934, 1161926119494898046, 1098303201729311850, 656739022994929394, 557853822098076778, 125270467199104794, 2112185949339734422, 1481681580676936598, 1697854904216285510, 936746129213485950, 0, 487, 487, 487, 1143, 487, 487, 487, 487, 487, 487, 43, 43, 487, 487, 43, 43, 487, 1310544477403689814, 487, 1143, 487, 487, 487, 1143, 487, 487, 487, 487, 487, 487, 487, 487, 927157585084151402, 0, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 1143, 1143, 151, 1143, 151, 1143, 151, 43, 151, 487, 43, 43, 151, 43, 43, 43, 296618637983217282] ++ tail) = some tail from by
      intro tail
      rfl) suffix8080
  | decide +kernel

theorem ok_root_7_10_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.l.v).add T4_10.l.v).add T5_7.r.v) T1_1.l T2_8.l T3_7.l T4_10.l T5_7.r suffix8080 = some suffix8081 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.l.v).add T4_10.l.v).add T5_7.r.v) T1_1.l T2_8.l T3_7.l T4_10.l T5_7.r ([8493518401862090] ++ tail) = some tail from by
      intro tail
      rfl) suffix8081
  | decide +kernel

theorem ok_root_7_10_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.l.v).add T4_10.r.v).add T5_7.l.v) T1_1.l T2_8.l T3_7.l T4_10.r T5_7.l suffix8081 = some suffix8162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.l.v).add T4_10.r.v).add T5_7.l.v) T1_1.l T2_8.l T3_7.l T4_10.r T5_7.l ([0, 1134904272815231702, 306144287395935530, 1652818702018687654, 801637925907993778, 1382602870677877350, 0, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 8739714869647234, 0, 43, 43, 43, 43, 43, 43, 21, 35445259286606946, 1265509494938874126, 21, 0, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 151, 43, 43, 151, 43, 43, 43, 43, 43, 43, 43, 43, 8124705852323554, 8543608430818046, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix8162
  | decide +kernel

theorem ok_root_7_10_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.l.v).add T4_10.r.v).add T5_7.r.v) T1_1.l T2_8.l T3_7.l T4_10.r T5_7.r suffix8162 = some suffix8163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.l.v).add T4_10.r.v).add T5_7.r.v) T1_1.l T2_8.l T3_7.l T4_10.r T5_7.r ([7619386054338978] ++ tail) = some tail from by
      intro tail
      rfl) suffix8163
  | decide +kernel

theorem ok_root_7_10_7_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_10.l.l T5_7.l.l suffix8164 = some suffix8165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_10.l.l T5_7.l.l ([1263901817167108562] ++ tail) = some tail from by
      intro tail
      rfl) suffix8165
  | decide +kernel

theorem ok_root_7_10_7_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_10.l.l T5_7.l.r suffix8165 = some suffix8166 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_10.l.l T5_7.l.r ([1043234231518976658] ++ tail) = some tail from by
      intro tail
      rfl) suffix8166
  | decide +kernel

theorem ok_root_7_10_7_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_10.l.r T5_7.l.l suffix8166 = some suffix8167 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_10.l.r T5_7.l.l ([664967047519214106] ++ tail) = some tail from by
      intro tail
      rfl) suffix8167
  | decide +kernel

theorem ok_root_7_10_7_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_10.l.r T5_7.l.r suffix8167 = some suffix8168 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_10.l.r T5_7.l.r ([466808663856208618] ++ tail) = some tail from by
      intro tail
      rfl) suffix8168
  | decide +kernel

theorem ok_root_7_10_7_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_10.l.l T5_7.l.l suffix8168 = some suffix8169 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_10.l.l T5_7.l.l ([1307574419931999526] ++ tail) = some tail from by
      intro tail
      rfl) suffix8169
  | decide +kernel

theorem ok_root_7_10_7_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_10.l.l T5_7.l.r suffix8169 = some suffix8169 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_10.l.l T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8169
  | decide +kernel

theorem ok_root_7_10_7_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_10.l.r T5_7.l.l suffix8169 = some suffix8170 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_10.l.r T5_7.l.l ([825618891352821206] ++ tail) = some tail from by
      intro tail
      rfl) suffix8170
  | decide +kernel

theorem ok_root_7_10_7_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_10.l.r T5_7.l.r suffix8170 = some suffix8170 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_10.l.r T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8170
  | decide +kernel

theorem ok_root_7_10_7_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_10.l.l T5_7.l.l suffix8170 = some suffix8203 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_10.l.l T5_7.l.l ([0, 487, 1203, 43, 43, 1203, 1203, 1203, 1203, 487, 487, 43, 43, 487, 1203, 43, 43, 487, 1203, 43, 43, 1203, 1203, 1203, 1203, 487, 487, 43, 43, 487, 487, 487, 487] ++ tail) = some tail from by
      intro tail
      rfl) suffix8203
  | decide +kernel

theorem ok_root_7_10_7_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_10.l.l T5_7.l.r suffix8203 = some suffix8204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_10.l.l T5_7.l.r ([1160301433333414698] ++ tail) = some tail from by
      intro tail
      rfl) suffix8204
  | decide +kernel

theorem ok_root_7_10_7_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_10.l.r T5_7.l.l suffix8204 = some suffix8237 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_10.l.r T5_7.l.l ([0, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43] ++ tail) = some tail from by
      intro tail
      rfl) suffix8237
  | decide +kernel

theorem ok_root_7_10_7_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_10.l.r T5_7.l.r suffix8237 = some suffix8238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_10.l.r T5_7.l.r ([448750284772531114] ++ tail) = some tail from by
      intro tail
      rfl) suffix8238
  | decide +kernel

theorem ok_root_7_10_7_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.l.l T5_7.l.l suffix8238 = some suffix8263 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.l.l T5_7.l.l ([0, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203, 1203] ++ tail) = some tail from by
      intro tail
      rfl) suffix8263
  | decide +kernel

theorem ok_root_7_10_7_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.l.l T5_7.l.r suffix8263 = some suffix8264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.l.l T5_7.l.r ([1253504836040560110] ++ tail) = some tail from by
      intro tail
      rfl) suffix8264
  | decide +kernel

theorem ok_root_7_10_7_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.l.r T5_7.l.l suffix8264 = some suffix8295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.l.r T5_7.l.l ([0, 662570190834126846, 13, 590512717046853630, 43, 13, 139, 1203, 43, 43, 43, 1599, 13, 1432150286266224502, 13, 139, 1203, 139, 158430838016696262, 139, 1203, 139, 13, 139, 1203, 43, 43, 139, 1203, 139, 977339144145833974] ++ tail) = some tail from by
      intro tail
      rfl) suffix8295
  | decide +kernel

theorem ok_root_7_10_7_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.l.r T5_7.l.r suffix8295 = some suffix8296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.l.r T5_7.l.r ([699465325186330302] ++ tail) = some tail from by
      intro tail
      rfl) suffix8296
  | decide +kernel

theorem ok_root_7_10_7_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.l.l T5_7.l.l suffix8296 = some suffix8297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.l.l T5_7.l.l ([475332224216988090] ++ tail) = some tail from by
      intro tail
      rfl) suffix8297
  | decide +kernel

theorem ok_root_7_10_7_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.l.l T5_7.l.r suffix8297 = some suffix8298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.l.l T5_7.l.r ([277376004614183658] ++ tail) = some tail from by
      intro tail
      rfl) suffix8298
  | decide +kernel

theorem ok_root_7_10_7_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.l.r T5_7.l.l suffix8298 = some suffix8299 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.l.r T5_7.l.l ([6993425496644018] ++ tail) = some tail from by
      intro tail
      rfl) suffix8299
  | decide +kernel

theorem ok_root_7_10_7_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.l.r T5_7.l.r suffix8299 = some suffix8300 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.l.r T5_7.l.r ([7125306573544114] ++ tail) = some tail from by
      intro tail
      rfl) suffix8300
  | decide +kernel

theorem ok_root_7_10_7_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.l.l T5_7.l.l suffix8300 = some suffix8301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.l.l T5_7.l.l ([527479742668250878] ++ tail) = some tail from by
      intro tail
      rfl) suffix8301
  | decide +kernel

theorem ok_root_7_10_7_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.l.l T5_7.l.r suffix8301 = some suffix8301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.l.l T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8301
  | decide +kernel

theorem ok_root_7_10_7_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.l.r T5_7.l.l suffix8301 = some suffix8302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.l.r T5_7.l.l ([158369660544409262] ++ tail) = some tail from by
      intro tail
      rfl) suffix8302
  | decide +kernel

theorem ok_root_7_10_7_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.l.r T5_7.l.r suffix8302 = some suffix8302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.l.r T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8302
  | decide +kernel

theorem ok_root_7_10_7_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.r T2_8.l.r T3_7.r.l T4_10.l.l T5_7.l.l suffix8302 = some suffix8335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.r T2_8.l.r T3_7.r.l T4_10.l.l T5_7.l.l ([0, 487, 487, 487, 1203, 487, 1203, 1203, 1203, 487, 487, 151, 487, 487, 487, 487, 487, 487, 1203, 487, 1143, 1203, 1203, 1203, 1203, 487, 487, 487, 487, 487, 487, 487, 487] ++ tail) = some tail from by
      intro tail
      rfl) suffix8335
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_08
