import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_07.Part008

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_0_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.r.v).add T4_0.r.v).add T5_10.r.v) T1_2.r T2_7.l T3_3.r T4_0.r T5_10.r suffix9606 = some suffix9606 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.r.v).add T4_0.r.v).add T5_10.r.v) T1_2.r T2_7.l T3_3.r T4_0.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9606
  | decide +kernel

theorem ok_root_3_0_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.l.v).add T4_0.l.v).add T5_10.l.v) T1_2.r T2_7.r T3_3.l T4_0.l T5_10.l suffix9606 = some suffix9614 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.l.v).add T4_0.l.v).add T5_10.l.v) T1_2.r T2_7.r T3_3.l T4_0.l T5_10.l ([0, 1976548079879103866, 1445404798809179874, 17, 2417742513804485614, 1994606458970989914, 2246588135895377346, 2039818376937702398] ++ tail) = some tail from by
      intro tail
      rfl) suffix9614
  | decide +kernel

theorem ok_root_3_0_10_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_3.l.l T4_0.l.l T5_10.r.l suffix9615 = some suffix9616 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_3.l.l T4_0.l.l T5_10.r.l ([1841616012792735058] ++ tail) = some tail from by
      intro tail
      rfl) suffix9616
  | decide +kernel

theorem ok_root_3_0_10_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_3.l.l T4_0.l.l T5_10.r.r suffix9616 = some suffix9649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_3.l.l T4_0.l.l T5_10.r.r ([0, 451, 451, 451, 451, 1517709000676119526, 451, 13, 451, 747, 451, 747, 451, 1143910411917292954, 451, 747, 451, 451, 451, 451, 451, 2004097502876914118, 451, 451, 451, 1463665616445625570, 451, 451, 451, 1562744954033664998, 451, 1877847119926227926, 451] ++ tail) = some tail from by
      intro tail
      rfl) suffix9649
  | decide +kernel

theorem ok_root_3_0_10_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_3.l.l T4_0.l.r T5_10.r.l suffix9649 = some suffix9650 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_3.l.l T4_0.l.r T5_10.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix9650
  | decide +kernel

theorem ok_root_3_0_10_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_3.l.l T4_0.l.r T5_10.r.r suffix9650 = some suffix9675 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_3.l.l T4_0.l.r T5_10.r.r ([0, 451, 451, 13, 451, 747, 451, 451, 747, 451, 747, 451, 451, 451, 13, 451, 451, 13, 451, 13, 451, 13, 451, 13, 451] ++ tail) = some tail from by
      intro tail
      rfl) suffix9675
  | decide +kernel

theorem ok_root_3_0_10_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_3.l.r T4_0.l.l T5_10.r.l suffix9675 = some suffix9676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_3.l.r T4_0.l.l T5_10.r.l ([1949887121585370014] ++ tail) = some tail from by
      intro tail
      rfl) suffix9676
  | decide +kernel

theorem ok_root_3_0_10_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_3.l.r T4_0.l.l T5_10.r.r suffix9676 = some suffix9677 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_3.l.r T4_0.l.l T5_10.r.r ([1850975347004846846] ++ tail) = some tail from by
      intro tail
      rfl) suffix9677
  | decide +kernel

theorem ok_root_3_0_10_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_3.l.r T4_0.l.r T5_10.r.l suffix9677 = some suffix9678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_3.l.r T4_0.l.r T5_10.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix9678
  | decide +kernel

theorem ok_root_3_0_10_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_3.l.r T4_0.l.r T5_10.r.r suffix9678 = some suffix9679 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_3.l.r T4_0.l.r T5_10.r.r ([2453920844119794614] ++ tail) = some tail from by
      intro tail
      rfl) suffix9679
  | decide +kernel

theorem ok_root_3_0_10_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_3.l.l T4_0.l.l T5_10.r.l suffix9679 = some suffix9680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_3.l.l T4_0.l.l T5_10.r.l ([1134902757907236666] ++ tail) = some tail from by
      intro tail
      rfl) suffix9680
  | decide +kernel

theorem ok_root_3_0_10_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_3.l.l T4_0.l.l T5_10.r.r suffix9680 = some suffix9713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_3.l.l T4_0.l.l T5_10.r.r ([0, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 71, 71, 1382530325928330882, 71, 207, 747, 1427636768004318578, 747, 71, 71, 71, 71, 207, 747, 1044831031521945378, 747] ++ tail) = some tail from by
      intro tail
      rfl) suffix9713
  | decide +kernel

theorem ok_root_3_0_10_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_3.l.l T4_0.l.r T5_10.r.l suffix9713 = some suffix9714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_3.l.l T4_0.l.r T5_10.r.l ([1751429671312254786] ++ tail) = some tail from by
      intro tail
      rfl) suffix9714
  | decide +kernel

theorem ok_root_3_0_10_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_3.l.l T4_0.l.r T5_10.r.r suffix9714 = some suffix9746 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_3.l.l T4_0.l.r T5_10.r.r ([0, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 1778504045768787618, 451, 13, 747, 1787634390133245338, 747, 13, 747, 1364375190215174154, 71, 13, 747, 747, 747, 1715480039281354514, 747] ++ tail) = some tail from by
      intro tail
      rfl) suffix9746
  | decide +kernel

theorem ok_root_3_0_10_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_3.l.r T4_0.l.l T5_10.r.l suffix9746 = some suffix9747 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_3.l.r T4_0.l.l T5_10.r.l ([1274514552195732946] ++ tail) = some tail from by
      intro tail
      rfl) suffix9747
  | decide +kernel

theorem ok_root_3_0_10_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_3.l.r T4_0.l.l T5_10.r.r suffix9747 = some suffix9778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_3.l.r T4_0.l.l T5_10.r.r ([0, 17, 747, 747, 747, 828659214476514706, 747, 17, 747, 747, 747, 17, 747, 17, 747, 1265507704725992642, 1080860514679633130, 1517708897756075122, 747, 1391608622915138502, 1238486643111744454, 1634802608108942198, 1111, 207, 747, 1125895944830719538, 747, 17, 801637659594847690, 17, 747] ++ tail) = some tail from by
      intro tail
      rfl) suffix9778
  | decide +kernel

theorem ok_root_3_0_10_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_3.l.r T4_0.l.r T5_10.r.l suffix9778 = some suffix9779 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_3.l.r T4_0.l.r T5_10.r.l ([1778609598541555178] ++ tail) = some tail from by
      intro tail
      rfl) suffix9779
  | decide +kernel

theorem ok_root_3_0_10_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_3.l.r T4_0.l.r T5_10.r.r suffix9779 = some suffix9780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_3.l.r T4_0.l.r T5_10.r.r ([1634731904767722962] ++ tail) = some tail from by
      intro tail
      rfl) suffix9780
  | decide +kernel

theorem ok_root_3_0_10_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_3.l.l T4_0.l.l T5_10.r.l suffix9780 = some suffix9781 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_3.l.l T4_0.l.l T5_10.r.l ([2498851287512073006] ++ tail) = some tail from by
      intro tail
      rfl) suffix9781
  | decide +kernel

theorem ok_root_3_0_10_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_3.l.l T4_0.l.l T5_10.r.r suffix9781 = some suffix9814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_3.l.l T4_0.l.l T5_10.r.r ([0, 451, 451, 451, 451, 2607271989848199174, 451, 2796141639451783406, 451, 207, 451, 2363822463637029798, 451, 207, 451, 2399991997943362158, 451, 3102105119516561414, 451, 3246114574414373014, 451, 3038993452461584390, 451, 3210112345820033030, 451, 207, 71, 2912953755088249374, 451, 207, 2984871392366366726, 2931135279155794142, 451] ++ tail) = some tail from by
      intro tail
      rfl) suffix9814
  | decide +kernel

theorem ok_root_3_0_10_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_3.l.l T4_0.l.r T5_10.r.l suffix9814 = some suffix9815 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_3.l.l T4_0.l.r T5_10.r.l ([2705735395595355170] ++ tail) = some tail from by
      intro tail
      rfl) suffix9815
  | decide +kernel

theorem ok_root_3_0_10_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_3.l.l T4_0.l.r T5_10.r.r suffix9815 = some suffix9816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_3.l.l T4_0.l.r T5_10.r.r ([3101827862515762006] ++ tail) = some tail from by
      intro tail
      rfl) suffix9816
  | decide +kernel

theorem ok_root_3_0_10_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_3.l.r T4_0.l.l T5_10.r.l suffix9816 = some suffix9817 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_3.l.r T4_0.l.l T5_10.r.l ([2634170382373171510] ++ tail) = some tail from by
      intro tail
      rfl) suffix9817
  | decide +kernel

theorem ok_root_3_0_10_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_3.l.r T4_0.l.l T5_10.r.r suffix9817 = some suffix9818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_3.l.r T4_0.l.l T5_10.r.r ([2877162898302038022] ++ tail) = some tail from by
      intro tail
      rfl) suffix9818
  | decide +kernel

theorem ok_root_3_0_10_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_3.l.r T4_0.l.r T5_10.r.l suffix9818 = some suffix9819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_3.l.r T4_0.l.r T5_10.r.l ([2795956921590243990] ++ tail) = some tail from by
      intro tail
      rfl) suffix9819
  | decide +kernel

theorem ok_root_3_0_10_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_3.l.r T4_0.l.r T5_10.r.r suffix9819 = some suffix9820 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_3.l.r T4_0.l.r T5_10.r.r ([3201201723149488366] ++ tail) = some tail from by
      intro tail
      rfl) suffix9820
  | decide +kernel

theorem ok_root_3_0_10_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_3.l.l T4_0.l.l T5_10.r.l suffix9820 = some suffix9853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_3.l.l T4_0.l.l T5_10.r.l ([0, 207, 71, 207, 207, 207, 207, 207, 207, 207, 71, 207, 71, 207, 207, 207, 207, 207, 71, 207, 71, 207, 207, 207, 207, 207, 71, 207, 71, 207, 207, 207, 207] ++ tail) = some tail from by
      intro tail
      rfl) suffix9853
  | decide +kernel

theorem ok_root_3_0_10_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_3.l.l T4_0.l.l T5_10.r.r suffix9853 = some suffix9886 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_3.l.l T4_0.l.l T5_10.r.r ([0, 71, 71, 71, 71, 207, 207, 207, 1111, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 207, 71, 207, 71, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix9886
  | decide +kernel

theorem ok_root_3_0_10_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_3.l.l T4_0.l.r T5_10.r.l suffix9886 = some suffix9887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_3.l.l T4_0.l.r T5_10.r.l ([2309620938559554994] ++ tail) = some tail from by
      intro tail
      rfl) suffix9887
  | decide +kernel

theorem ok_root_3_0_10_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_3.l.l T4_0.l.r T5_10.r.r suffix9887 = some suffix9920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_3.l.l T4_0.l.r T5_10.r.r ([0, 2228608921925633426, 71, 13, 2597561044073047554, 2228749659213014138, 1111, 13, 1111, 71, 71, 2129468157668984626, 71, 1111, 71, 2102578501094950450, 747, 71, 71, 13, 3173665554810356906, 2696860137803105094, 1111, 2795781000077394926, 1111, 71, 71, 71, 71, 71, 71, 2507664973159933234, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix9920
  | decide +kernel

theorem ok_root_3_0_10_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_3.l.r T4_0.l.l T5_10.r.l suffix9920 = some suffix9921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_3.l.r T4_0.l.l T5_10.r.l ([1985995083533751062] ++ tail) = some tail from by
      intro tail
      rfl) suffix9921
  | decide +kernel

theorem ok_root_3_0_10_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_3.l.r T4_0.l.l T5_10.r.r suffix9921 = some suffix9954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_3.l.r T4_0.l.l T5_10.r.r ([0, 207, 207, 207, 1111, 207, 1868761828209717686, 2112183928226460014, 1111, 207, 207, 207, 207, 207, 207, 207, 1111, 207, 207, 207, 207, 207, 207, 207, 1111, 207, 207, 207, 207, 207, 207, 207, 207] ++ tail) = some tail from by
      intro tail
      rfl) suffix9954
  | decide +kernel

theorem ok_root_3_0_10_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_3.l.r T4_0.l.r T5_10.r.l suffix9954 = some suffix9955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_3.l.r T4_0.l.r T5_10.r.l ([2327820054804816930] ++ tail) = some tail from by
      intro tail
      rfl) suffix9955
  | decide +kernel

theorem ok_root_3_0_10_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_3.l.r T4_0.l.r T5_10.r.r suffix9955 = some suffix9988 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_3.l.r T4_0.l.r T5_10.r.r ([0, 1111, 1111, 13, 1111, 2337082340506071590, 1111, 2489940845288932078, 1111, 1111, 747, 1111, 747, 1111, 1111, 1111, 1111, 2715015273608339998, 1111, 2804902548386538222, 1111, 2787204808865755358, 1111, 2850044097625792990, 1111, 207, 207, 1111, 1111, 207, 1111, 1111, 1111] ++ tail) = some tail from by
      intro tail
      rfl) suffix9988
  | decide +kernel

theorem ok_root_3_0_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.l.v).add T4_0.l.v).add T5_10.r.v) T1_2.r T2_7.r T3_3.l T4_0.l T5_10.r suffix9614 = some suffix9988 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_7.r T3_3.l T4_0.l T5_10.r suffix9615 = some suffix9988
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9780)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9679)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9675)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9649)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9616)
            · exact ok_root_3_0_10_b25_b0
            · exact ok_root_3_0_10_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9650)
            · exact ok_root_3_0_10_b25_b2
            · exact ok_root_3_0_10_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9677)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9676)
            · exact ok_root_3_0_10_b25_b4
            · exact ok_root_3_0_10_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9678)
            · exact ok_root_3_0_10_b25_b6
            · exact ok_root_3_0_10_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9746)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9713)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9680)
            · exact ok_root_3_0_10_b25_b8
            · exact ok_root_3_0_10_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9714)
            · exact ok_root_3_0_10_b25_b10
            · exact ok_root_3_0_10_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9778)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9747)
            · exact ok_root_3_0_10_b25_b12
            · exact ok_root_3_0_10_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9779)
            · exact ok_root_3_0_10_b25_b14
            · exact ok_root_3_0_10_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9820)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9816)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9814)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9781)
            · exact ok_root_3_0_10_b25_b16
            · exact ok_root_3_0_10_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9815)
            · exact ok_root_3_0_10_b25_b18
            · exact ok_root_3_0_10_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9818)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9817)
            · exact ok_root_3_0_10_b25_b20
            · exact ok_root_3_0_10_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9819)
            · exact ok_root_3_0_10_b25_b22
            · exact ok_root_3_0_10_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9920)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9886)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9853)
            · exact ok_root_3_0_10_b25_b24
            · exact ok_root_3_0_10_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9887)
            · exact ok_root_3_0_10_b25_b26
            · exact ok_root_3_0_10_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9921)
            · exact ok_root_3_0_10_b25_b28
            · exact ok_root_3_0_10_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9955)
            · exact ok_root_3_0_10_b25_b30
            · exact ok_root_3_0_10_b25_b31

theorem ok_root_3_0_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.l.v).add T4_0.r.v).add T5_10.l.v) T1_2.r T2_7.r T3_3.l T4_0.r T5_10.l suffix9988 = some suffix9989 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.l.v).add T4_0.r.v).add T5_10.l.v) T1_2.r T2_7.r T3_3.l T4_0.r T5_10.l ([2570609814453716514] ++ tail) = some tail from by
      intro tail
      rfl) suffix9989
  | decide +kernel

theorem ok_root_3_0_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.l.v).add T4_0.r.v).add T5_10.r.v) T1_2.r T2_7.r T3_3.l T4_0.r T5_10.r suffix9989 = some suffix10001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.l.v).add T4_0.r.v).add T5_10.r.v) T1_2.r T2_7.r T3_3.l T4_0.r T5_10.r ([0, 13, 13, 2237431403272505362, 2255630519463355994, 13, 13, 13, 2849591099316250226, 2561734556720227570, 2822820189897581690, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix10001
  | decide +kernel

theorem ok_root_3_0_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.r.v).add T4_0.l.v).add T5_10.l.v) T1_2.r T2_7.r T3_3.r T4_0.l T5_10.l suffix10001 = some suffix10002 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.r.v).add T4_0.l.v).add T5_10.l.v) T1_2.r T2_7.r T3_3.r T4_0.l T5_10.l ([2346327034381381934] ++ tail) = some tail from by
      intro tail
      rfl) suffix10002
  | decide +kernel

theorem ok_root_3_0_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.r.v).add T4_0.l.v).add T5_10.r.v) T1_2.r T2_7.r T3_3.r T4_0.l T5_10.r suffix10002 = some suffix10014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.r.v).add T4_0.l.v).add T5_10.r.v) T1_2.r T2_7.r T3_3.r T4_0.l T5_10.r ([0, 2688354315046203678, 17, 1310544121319502970, 17, 1814946481534448606, 2912989934635249670, 3201166967913615366, 2130198455534563670, 2202247811062296638, 2418103153375441502, 2661499843099775054] ++ tail) = some tail from by
      intro tail
      rfl) suffix10014
  | decide +kernel

theorem ok_root_3_0_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.r.v).add T4_0.r.v).add T5_10.l.v) T1_2.r T2_7.r T3_3.r T4_0.r T5_10.l suffix10014 = some suffix10014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.r.v).add T4_0.r.v).add T5_10.l.v) T1_2.r T2_7.r T3_3.r T4_0.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10014
  | decide +kernel

theorem ok_root_3_0_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.r.v).add T4_0.r.v).add T5_10.r.v) T1_2.r T2_7.r T3_3.r T4_0.r T5_10.r suffix10014 = some suffix10017 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.r.v).add T4_0.r.v).add T5_10.r.v) T1_2.r T2_7.r T3_3.r T4_0.r T5_10.r ([0, 2336880030449919114, 2895115278179189358] ++ tail) = some tail from by
      intro tail
      rfl) suffix10017
  | decide +kernel

theorem ok_root_3_0_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_7.v).add T3_3.v).add T4_0.v).add T5_10.v) T1_2 T2_7 T3_3 T4_0 T5_10 suffix9562 = some suffix10017 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_7 T3_3 T4_0 T5_10 suffix9563 = some suffix10017
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9589)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9569)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9569)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9568)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9564)
            · exact ok_root_3_0_10_b0
            · exact ok_root_3_0_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9568)
            · exact ok_root_3_0_10_b2
            · exact ok_root_3_0_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9569)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9569)
            · exact ok_root_3_0_10_b4
            · exact ok_root_3_0_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9569)
            · exact ok_root_3_0_10_b6
            · exact ok_root_3_0_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9587)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9586)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9570)
            · exact ok_root_3_0_10_b8
            · exact ok_root_3_0_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9586)
            · exact ok_root_3_0_10_b10
            · exact ok_root_3_0_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9588)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9587)
            · exact ok_root_3_0_10_b12
            · exact ok_root_3_0_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9588)
            · exact ok_root_3_0_10_b14
            · exact ok_root_3_0_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9606)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9605)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9604)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9590)
            · exact ok_root_3_0_10_b16
            · exact ok_root_3_0_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9604)
            · exact ok_root_3_0_10_b18
            · exact ok_root_3_0_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9606)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9605)
            · exact ok_root_3_0_10_b20
            · exact ok_root_3_0_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9606)
            · exact ok_root_3_0_10_b22
            · exact ok_root_3_0_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10001)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9988)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9614)
            · exact ok_root_3_0_10_b24
            · exact ok_root_3_0_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9989)
            · exact ok_root_3_0_10_b26
            · exact ok_root_3_0_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10014)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10002)
            · exact ok_root_3_0_10_b28
            · exact ok_root_3_0_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10014)
            · exact ok_root_3_0_10_b30
            · exact ok_root_3_0_10_b31

theorem ok_root_3_0_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_7.l T3_3.l T4_0.l T5_11.l suffix10018 = some suffix10024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_7.l T3_3.l T4_0.l T5_11.l ([0, 423334908454591082, 3561173348961532542, 3470235817424530318, 3948377046742502102, 4608863258612349674] ++ tail) = some tail from by
      intro tail
      rfl) suffix10024
  | decide +kernel

theorem ok_root_3_0_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_7.l T3_3.l T4_0.l T5_11.r suffix10024 = some suffix10025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_7.l T3_3.l T4_0.l T5_11.r ([3699431631869242382] ++ tail) = some tail from by
      intro tail
      rfl) suffix10025
  | decide +kernel

theorem ok_root_3_0_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_7.l T3_3.l T4_0.r T5_11.l suffix10025 = some suffix10028 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_7.l T3_3.l T4_0.r T5_11.l ([0, 13, 4608748422639814874] ++ tail) = some tail from by
      intro tail
      rfl) suffix10028
  | decide +kernel

theorem ok_root_3_0_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_7.l T3_3.l T4_0.r T5_11.r suffix10028 = some suffix10029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_7.l T3_3.l T4_0.r T5_11.r ([4608353863535930258] ++ tail) = some tail from by
      intro tail
      rfl) suffix10029
  | decide +kernel

theorem ok_root_3_0_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_7.l T3_3.r T4_0.l T5_11.l suffix10029 = some suffix10029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_7.l T3_3.r T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10029
  | decide +kernel

theorem ok_root_3_0_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_7.l T3_3.r T4_0.l T5_11.r suffix10029 = some suffix10029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_7.l T3_3.r T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10029
  | decide +kernel

theorem ok_root_3_0_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_7.l T3_3.r T4_0.r T5_11.l suffix10029 = some suffix10029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_7.l T3_3.r T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10029
  | decide +kernel

theorem ok_root_3_0_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_7.l T3_3.r T4_0.r T5_11.r suffix10029 = some suffix10029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_3.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_7.l T3_3.r T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10029
  | decide +kernel

theorem ok_root_3_0_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_7.r T3_3.l T4_0.l T5_11.l suffix10029 = some suffix10188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_7.r T3_3.l T4_0.l T5_11.l ([0, 8907393957038954, 9, 675535741516114802, 485866690104659966, 8617492480617378, 135104370296581246, 0, 451, 451, 451, 451, 747, 747, 747, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 0, 747, 451, 451, 451, 451, 451, 451, 451, 451, 0, 747, 747, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 747, 451, 0, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 801637736287803234, 3881992953407003046, 3790743242172250866, 0, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 451, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 0, 747, 451, 747, 747, 747, 747, 747, 747, 747, 0, 747, 747, 451, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 0, 451, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 747, 108083720265963962, 9, 0, 747, 747, 747, 747, 747, 747, 747, 747, 747, 3282184290730437722] ++ tail) = some tail from by
      intro tail
      rfl) suffix10188
  | decide +kernel

theorem ok_root_3_0_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_7.r T3_3.l T4_0.l T5_11.r suffix10188 = some suffix10194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_7.r T3_3.l T4_0.l T5_11.r ([0, 9, 3162098061696216742, 9, 3132405015890890750, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix10194
  | decide +kernel

theorem ok_root_3_0_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_7.r T3_3.l T4_0.r T5_11.l suffix10194 = some suffix10203 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_7.r T3_3.l T4_0.r T5_11.l ([0, 13, 4506563915681898322, 13, 4610569121008589782, 1697219350296292154, 3637633689124921342, 1778539229805111466, 4282452998255148562] ++ tail) = some tail from by
      intro tail
      rfl) suffix10203
  | decide +kernel

theorem ok_root_3_0_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_7.r T3_3.l T4_0.r T5_11.r suffix10203 = some suffix10207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_7.r T3_3.l T4_0.r T5_11.r ([0, 4499103116293512686, 3582790843453218814, 4265699284416585726] ++ tail) = some tail from by
      intro tail
      rfl) suffix10207
  | decide +kernel

theorem ok_root_3_0_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_7.r T3_3.r T4_0.l T5_11.l suffix10207 = some suffix10211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_7.r T3_3.r T4_0.l T5_11.l ([0, 9, 1161925324916987554, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix10211
  | decide +kernel

theorem ok_root_3_0_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_7.r T3_3.r T4_0.l T5_11.r suffix10211 = some suffix10211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_7.r T3_3.r T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10211
  | decide +kernel

theorem ok_root_3_0_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_7.r T3_3.r T4_0.r T5_11.l suffix10211 = some suffix10214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_7.r T3_3.r T4_0.r T5_11.l ([0, 1985968694960645618, 4084325791819250222] ++ tail) = some tail from by
      intro tail
      rfl) suffix10214
  | decide +kernel

theorem ok_root_3_0_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_7.r T3_3.r T4_0.r T5_11.r suffix10214 = some suffix10215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_3.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_7.r T3_3.r T4_0.r T5_11.r ([4398500738261322410] ++ tail) = some tail from by
      intro tail
      rfl) suffix10215
  | decide +kernel

theorem ok_root_3_0_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_7.l T3_3.l T4_0.l T5_11.l suffix10215 = some suffix10322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_7.l T3_3.l T4_0.l T5_11.l ([0, 3979406107352231958, 13, 0, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 3992042058619836954, 0, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 0, 451, 451, 451, 451, 451, 451, 451, 451, 451, 3083889529988313310, 9, 3916777418999140358, 4608811715729273326, 4203795149604868102, 0, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 4608296413296224230, 0, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 0, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 3691009443144110086, 4608390593427296294, 4060172074997583878, 4608389770206150990] ++ tail) = some tail from by
      intro tail
      rfl) suffix10322
  | decide +kernel

theorem ok_root_3_0_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_7.l T3_3.l T4_0.l T5_11.r suffix10322 = some suffix10327 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_7.l T3_3.l T4_0.l T5_11.r ([0, 9, 4345981385331214474, 4138816197303453482, 4327966888607885042] ++ tail) = some tail from by
      intro tail
      rfl) suffix10327
  | decide +kernel

theorem ok_root_3_0_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_7.l T3_3.l T4_0.r T5_11.l suffix10327 = some suffix10336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_7.l T3_3.l T4_0.r T5_11.l ([0, 13, 4609135565074283246, 13, 21, 13, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix10336
  | decide +kernel

theorem ok_root_3_0_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_7.l T3_3.l T4_0.r T5_11.r suffix10336 = some suffix10339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_7.l T3_3.l T4_0.r T5_11.r ([0, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix10339
  | decide +kernel

theorem ok_root_3_0_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_7.l T3_3.r T4_0.l T5_11.l suffix10339 = some suffix10340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_7.l T3_3.r T4_0.l T5_11.l ([4609989876198682814] ++ tail) = some tail from by
      intro tail
      rfl) suffix10340
  | decide +kernel

theorem ok_root_3_0_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_7.l T3_3.r T4_0.l T5_11.r suffix10340 = some suffix10340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_7.l T3_3.r T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10340
  | decide +kernel

theorem ok_root_3_0_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_7.l T3_3.r T4_0.r T5_11.l suffix10340 = some suffix10341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_7.l T3_3.r T4_0.r T5_11.l ([4609645915356750462] ++ tail) = some tail from by
      intro tail
      rfl) suffix10341
  | decide +kernel

theorem ok_root_3_0_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_7.l T3_3.r T4_0.r T5_11.r suffix10341 = some suffix10342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_3.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_7.l T3_3.r T4_0.r T5_11.r ([4608592011063502186] ++ tail) = some tail from by
      intro tail
      rfl) suffix10342
  | decide +kernel

theorem ok_root_3_0_11_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.l T3_3.l.l T4_0.l.l T5_11.l.l suffix10343 = some suffix10376 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.l T3_3.l.l T4_0.l.l T5_11.l.l ([0, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451] ++ tail) = some tail from by
      intro tail
      rfl) suffix10376
  | decide +kernel

theorem ok_root_3_0_11_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.l T3_3.l.l T4_0.l.l T5_11.l.r suffix10376 = some suffix10405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_7.r.l T3_3.l.l T4_0.l.l T5_11.l.r ([0, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451] ++ tail) = some tail from by
      intro tail
      rfl) suffix10405
  | decide +kernel

theorem ok_root_3_0_11_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.l T3_3.l.l T4_0.l.r T5_11.l.l suffix10405 = some suffix10438 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_7.r.l T3_3.l.l T4_0.l.r T5_11.l.l ([0, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451] ++ tail) = some tail from by
      intro tail
      rfl) suffix10438
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_07
