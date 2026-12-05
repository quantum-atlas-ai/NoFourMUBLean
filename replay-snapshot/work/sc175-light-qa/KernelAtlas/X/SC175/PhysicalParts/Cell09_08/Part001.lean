import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell09_08.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_0_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_8.l T3_8.l T4_0.r T5_5.r suffix441 = some suffix441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_8.l T3_8.l T4_0.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix441
  | decide +kernel

theorem ok_root_8_0_5_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_0.l.l T5_5.l.l suffix442 = some suffix475 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_0.l.l T5_5.l.l ([0, 3481290232958499602, 3260613928694094998, 3607390958092196370, 3404729048000404354, 1471, 687, 1471, 1471, 3404729142120979226, 3224585208733154390, 3508311856258038338, 3350685920981932914, 1471, 3125506094248656110, 1471, 3323664357602515898, 3562354799032720306, 3224892655808814158, 3652426774316645050, 3458807252096392178, 3481474577740078010, 687, 3733491473279261370, 3359939020539829218, 3472282935053564826, 3296677785614949534, 3553347693944765122, 3413736165734562778, 3458772127665257458, 3152764813180935358, 3589376465269324506, 3404728957977803814] ++ tail) = some tail from by
      intro tail
      rfl) suffix475
  | decide +kernel

theorem ok_root_8_0_5_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_0.l.l T5_5.l.r suffix475 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_0.l.l T5_5.l.r ([2909851848175262918] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_8_0_5_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_0.l.r T5_5.l.l suffix476 = some suffix477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_0.l.r T5_5.l.l ([3571362049622063682] ++ tail) = some tail from by
      intro tail
      rfl) suffix477
  | decide +kernel

theorem ok_root_8_0_5_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_0.l.r T5_5.l.r suffix477 = some suffix478 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_0.l.r T5_5.l.r ([3278698520084749358] ++ tail) = some tail from by
      intro tail
      rfl) suffix478
  | decide +kernel

theorem ok_root_8_0_5_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_0.l.l T5_5.l.l suffix478 = some suffix511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_0.l.l T5_5.l.l ([0, 363, 687, 1471, 687, 363, 363, 363, 687, 363, 1471, 1471, 1471, 363, 363, 363, 363, 363, 687, 1471, 687, 363, 363, 363, 687, 363, 2954843821009018110, 1471, 1471, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix511
  | decide +kernel

theorem ok_root_8_0_5_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_0.l.l T5_5.l.r suffix511 = some suffix544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_0.l.l T5_5.l.r ([0, 687, 687, 687, 687, 687, 687, 687, 687, 2603598556300320238, 2414719909159247334, 1471, 2720718419069508950, 1471, 687, 1471, 2468763053206805942, 687, 687, 687, 687, 687, 687, 687, 687, 2711913263766969654, 687, 2981883002407099574, 2783953265669184734, 687, 687, 1471, 687] ++ tail) = some tail from by
      intro tail
      rfl) suffix544
  | decide +kernel

theorem ok_root_8_0_5_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_0.l.r T5_5.l.l suffix544 = some suffix577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_0.l.r T5_5.l.l ([0, 1471, 1471, 1471, 1471, 1471, 1471, 279, 1471, 1471, 1471, 1471, 1471, 1471, 1471, 1471, 1471, 1471, 1471, 4075764890357864498, 3787534651711773218, 1471, 1471, 1471, 1471, 1471, 1471, 3850585123406526666, 3643419626547100250, 1471, 1471, 1471, 1471] ++ tail) = some tail from by
      intro tail
      rfl) suffix577
  | decide +kernel

theorem ok_root_8_0_5_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_0.l.r T5_5.l.r suffix577 = some suffix610 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_0.l.r T5_5.l.r ([0, 1471, 687, 3499304550236584738, 3197809622857554950, 687, 687, 1471, 3080944559232916482, 1471, 2999677760495951062, 3413736264418335530, 3260613937367899222, 1471, 2810746379687697670, 1471, 3134706554511563878, 687, 687, 3463460239418858330, 3171016491659172834, 687, 687, 3405150715537005354, 3072157030459382738, 3251826369960614966, 3008904600204876926, 3472282918120930210, 3215832774501997606, 1471, 2856001994965916830, 3440889533384629154, 3116955755442347038] ++ tail) = some tail from by
      intro tail
      rfl) suffix610
  | decide +kernel

theorem ok_root_8_0_5_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_0.l.l T5_5.l.l suffix610 = some suffix611 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_0.l.l T5_5.l.l ([3278628283885362162] ++ tail) = some tail from by
      intro tail
      rfl) suffix611
  | decide +kernel

theorem ok_root_8_0_5_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_0.l.l T5_5.l.r suffix611 = some suffix612 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_0.l.l T5_5.l.r ([3071489141179948390] ++ tail) = some tail from by
      intro tail
      rfl) suffix612
  | decide +kernel

theorem ok_root_8_0_5_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_0.l.r T5_5.l.l suffix612 = some suffix613 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_0.l.r T5_5.l.l ([3404728957546617514] ++ tail) = some tail from by
      intro tail
      rfl) suffix613
  | decide +kernel

theorem ok_root_8_0_5_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_0.l.r T5_5.l.r suffix613 = some suffix614 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_0.l.r T5_5.l.r ([3242599422760410126] ++ tail) = some tail from by
      intro tail
      rfl) suffix614
  | decide +kernel

theorem ok_root_8_0_5_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_0.l.l T5_5.l.l suffix614 = some suffix647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_0.l.l T5_5.l.l ([0, 363, 2927347933622115710, 1471, 1471, 363, 363, 363, 363, 363, 2927347993475136798, 3332671745123568290, 3161534985245842402, 363, 363, 363, 363, 363, 363, 363, 3296642674106465390, 363, 363, 363, 363, 363, 3071462907192753502, 3395721917021027098, 3251606772053867582, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix647
  | decide +kernel

theorem ok_root_8_0_5_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_0.l.l T5_5.l.r suffix647 = some suffix648 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_0.l.l T5_5.l.r ([2684417110544752198] ++ tail) = some tail from by
      intro tail
      rfl) suffix648
  | decide +kernel

theorem ok_root_8_0_5_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_0.l.r T5_5.l.l suffix648 = some suffix649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_0.l.r T5_5.l.l ([3431750563825392234] ++ tail) = some tail from by
      intro tail
      rfl) suffix649
  | decide +kernel

theorem ok_root_8_0_5_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_0.l.r T5_5.l.r suffix649 = some suffix650 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_0.l.r T5_5.l.r ([3143520278194445438] ++ tail) = some tail from by
      intro tail
      rfl) suffix650
  | decide +kernel

theorem ok_root_8_0_5_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_0.l.l T5_5.l.l suffix650 = some suffix651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_0.l.l T5_5.l.l ([3279111464094276630] ++ tail) = some tail from by
      intro tail
      rfl) suffix651
  | decide +kernel

theorem ok_root_8_0_5_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_0.l.l T5_5.l.r suffix651 = some suffix652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_0.l.l T5_5.l.r ([2937163382115015790] ++ tail) = some tail from by
      intro tail
      rfl) suffix652
  | decide +kernel

theorem ok_root_8_0_5_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_0.l.r T5_5.l.l suffix652 = some suffix653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_0.l.r T5_5.l.l ([3607408207296732042] ++ tail) = some tail from by
      intro tail
      rfl) suffix653
  | decide +kernel

theorem ok_root_8_0_5_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_0.l.r T5_5.l.r suffix653 = some suffix654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_0.l.r T5_5.l.r ([3171007626846673950] ++ tail) = some tail from by
      intro tail
      rfl) suffix654
  | decide +kernel

theorem ok_root_8_0_5_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_0.l.l T5_5.l.l suffix654 = some suffix687 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_0.l.l T5_5.l.l ([0, 3243398974438120354, 687, 3580852364552182506, 3189294386554870730, 363, 363, 363, 687, 363, 2964105797870558358, 3598550455707245426, 3225068354440010782, 363, 363, 363, 363, 3180550718029306802, 5, 3441513274598759202, 3144434157547953098, 363, 2784607690226146366, 3378744028542540522, 3045596617886407610, 3198310313157991430, 2964281530827938918, 3450256874388069258, 3171236067634322438, 363, 363, 363, 3063378194666101766] ++ tail) = some tail from by
      intro tail
      rfl) suffix687
  | decide +kernel

theorem ok_root_8_0_5_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_0.l.l T5_5.l.r suffix687 = some suffix688 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_0.l.l T5_5.l.r ([2712291049321012390] ++ tail) = some tail from by
      intro tail
      rfl) suffix688
  | decide +kernel

theorem ok_root_8_0_5_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_0.l.r T5_5.l.l suffix688 = some suffix689 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_0.l.r T5_5.l.l ([3661697315707558658] ++ tail) = some tail from by
      intro tail
      rfl) suffix689
  | decide +kernel

theorem ok_root_8_0_5_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_0.l.r T5_5.l.r suffix689 = some suffix690 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_0.l.r T5_5.l.r ([3063176090659855374] ++ tail) = some tail from by
      intro tail
      rfl) suffix690
  | decide +kernel

theorem ok_root_8_0_5_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_0.l.l T5_5.l.l suffix690 = some suffix691 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_0.l.l T5_5.l.l ([3386714404891401422] ++ tail) = some tail from by
      intro tail
      rfl) suffix691
  | decide +kernel

theorem ok_root_8_0_5_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_0.l.l T5_5.l.r suffix691 = some suffix692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_0.l.l T5_5.l.r ([3053887742602648782] ++ tail) = some tail from by
      intro tail
      rfl) suffix692
  | decide +kernel

theorem ok_root_8_0_5_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_0.l.r T5_5.l.l suffix692 = some suffix693 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_0.l.r T5_5.l.l ([3449764773817080730] ++ tail) = some tail from by
      intro tail
      rfl) suffix693
  | decide +kernel

theorem ok_root_8_0_5_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_0.l.r T5_5.l.r suffix693 = some suffix694 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_0.l.r T5_5.l.r ([3287723199847996558] ++ tail) = some tail from by
      intro tail
      rfl) suffix694
  | decide +kernel

theorem ok_root_8_0_5_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_0.l.l T5_5.l.l suffix694 = some suffix695 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_0.l.l T5_5.l.l ([3215806154277920038] ++ tail) = some tail from by
      intro tail
      rfl) suffix695
  | decide +kernel

theorem ok_root_8_0_5_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_0.l.l T5_5.l.r suffix695 = some suffix696 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_0.l.l T5_5.l.r ([2810948346334682422] ++ tail) = some tail from by
      intro tail
      rfl) suffix696
  | decide +kernel

theorem ok_root_8_0_5_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_0.l.r T5_5.l.l suffix696 = some suffix697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_0.l.r T5_5.l.l ([3508311465998474138] ++ tail) = some tail from by
      intro tail
      rfl) suffix697
  | decide +kernel

theorem ok_root_8_0_5_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_0.l.r T5_5.l.r suffix697 = some suffix698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_0.l.r T5_5.l.r ([3170814207255911590] ++ tail) = some tail from by
      intro tail
      rfl) suffix698
  | decide +kernel

theorem ok_root_8_0_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.l T2_8.l T3_8.r T4_0.l T5_5.l suffix441 = some suffix698 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_8.l T3_8.r T4_0.l T5_5.l suffix442 = some suffix698
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix650)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix610)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix478)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix476)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix475)
            · exact ok_root_8_0_5_b4_b0
            · exact ok_root_8_0_5_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix477)
            · exact ok_root_8_0_5_b4_b2
            · exact ok_root_8_0_5_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix544)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix511)
            · exact ok_root_8_0_5_b4_b4
            · exact ok_root_8_0_5_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix577)
            · exact ok_root_8_0_5_b4_b6
            · exact ok_root_8_0_5_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix614)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix612)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix611)
            · exact ok_root_8_0_5_b4_b8
            · exact ok_root_8_0_5_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix613)
            · exact ok_root_8_0_5_b4_b10
            · exact ok_root_8_0_5_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix648)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix647)
            · exact ok_root_8_0_5_b4_b12
            · exact ok_root_8_0_5_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix649)
            · exact ok_root_8_0_5_b4_b14
            · exact ok_root_8_0_5_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix690)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix654)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix652)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix651)
            · exact ok_root_8_0_5_b4_b16
            · exact ok_root_8_0_5_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix653)
            · exact ok_root_8_0_5_b4_b18
            · exact ok_root_8_0_5_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix688)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix687)
            · exact ok_root_8_0_5_b4_b20
            · exact ok_root_8_0_5_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix689)
            · exact ok_root_8_0_5_b4_b22
            · exact ok_root_8_0_5_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix694)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix691)
            · exact ok_root_8_0_5_b4_b24
            · exact ok_root_8_0_5_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix693)
            · exact ok_root_8_0_5_b4_b26
            · exact ok_root_8_0_5_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix696)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix695)
            · exact ok_root_8_0_5_b4_b28
            · exact ok_root_8_0_5_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix697)
            · exact ok_root_8_0_5_b4_b30
            · exact ok_root_8_0_5_b4_b31

theorem ok_root_8_0_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_8.l T3_8.r T4_0.l T5_5.r suffix698 = some suffix712 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_8.l T3_8.r T4_0.l T5_5.r ([0, 2639978823680007366, 2927866221003021414, 2270987033537158478, 2702941206106610846, 2496039463071784094, 2405686287349587414, 2846608068202994982, 5, 5, 2784216856574041166, 5, 2613062624425811206, 2891951610001366190] ++ tail) = some tail from by
      intro tail
      rfl) suffix712
  | decide +kernel

theorem ok_root_8_0_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_8.l T3_8.r T4_0.r T5_5.l suffix712 = some suffix723 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_8.l T3_8.r T4_0.r T5_5.l ([0, 3413736122915052290, 3886613808920106938, 3490297205112437426, 3616397960193685802, 17, 3341678537228303074, 3922642340103412074, 3423024402353101674, 3589376250613537314, 3404728777723542474] ++ tail) = some tail from by
      intro tail
      rfl) suffix723
  | decide +kernel

theorem ok_root_8_0_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_8.l T3_8.r T4_0.r T5_5.r suffix723 = some suffix724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_8.l T3_8.r T4_0.r T5_5.r ([3053448015613369462] ++ tail) = some tail from by
      intro tail
      rfl) suffix724
  | decide +kernel

theorem ok_root_8_0_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.l T2_8.r T3_8.l T4_0.l T5_5.l suffix724 = some suffix724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.l T2_8.r T3_8.l T4_0.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix724
  | decide +kernel

theorem ok_root_8_0_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_8.r T3_8.l T4_0.l T5_5.r suffix724 = some suffix724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_8.r T3_8.l T4_0.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix724
  | decide +kernel

theorem ok_root_8_0_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_8.r T3_8.l T4_0.r T5_5.l suffix724 = some suffix724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_8.r T3_8.l T4_0.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix724
  | decide +kernel

theorem ok_root_8_0_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_8.r T3_8.l T4_0.r T5_5.r suffix724 = some suffix724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_8.r T3_8.l T4_0.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix724
  | decide +kernel

theorem ok_root_8_0_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.l T2_8.r T3_8.r T4_0.l T5_5.l suffix724 = some suffix735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.l T2_8.r T3_8.r T4_0.l T5_5.l ([0, 3026426936043773078, 2792239815977188910, 17, 3098484333074906174, 3305649697167137918, 3179548950474874174, 2945581655215054294, 3341678442571291570, 3206570522720812246, 3125505844763679974] ++ tail) = some tail from by
      intro tail
      rfl) suffix735
  | decide +kernel

theorem ok_root_8_0_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_8.r T3_8.r T4_0.l T5_5.r suffix735 = some suffix736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_8.r T3_8.r T4_0.l T5_5.r ([2909332870185303430] ++ tail) = some tail from by
      intro tail
      rfl) suffix736
  | decide +kernel

theorem ok_root_8_0_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_8.r T3_8.r T4_0.r T5_5.l suffix736 = some suffix737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_8.r T3_8.r T4_0.r T5_5.l ([3071462215779691290] ++ tail) = some tail from by
      intro tail
      rfl) suffix737
  | decide +kernel

theorem ok_root_8_0_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_8.r T3_8.r T4_0.r T5_5.r suffix737 = some suffix738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_8.r T3_8.r T4_0.r T5_5.r ([3017419089330830338] ++ tail) = some tail from by
      intro tail
      rfl) suffix738
  | decide +kernel

theorem ok_root_8_0_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_8.l T3_8.l T4_0.l T5_5.l suffix738 = some suffix739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_8.l T3_8.l T4_0.l T5_5.l ([3153116270442847382] ++ tail) = some tail from by
      intro tail
      rfl) suffix739
  | decide +kernel

theorem ok_root_8_0_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_8.l T3_8.l T4_0.l T5_5.r suffix739 = some suffix739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_8.l T3_8.l T4_0.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix739
  | decide +kernel

theorem ok_root_8_0_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_8.l T3_8.l T4_0.r T5_5.l suffix739 = some suffix739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_8.l T3_8.l T4_0.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix739
  | decide +kernel

theorem ok_root_8_0_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_8.l T3_8.l T4_0.r T5_5.r suffix739 = some suffix739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_8.l T3_8.l T4_0.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix739
  | decide +kernel

theorem ok_root_8_0_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_8.l T3_8.r T4_0.l T5_5.l suffix739 = some suffix753 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_8.l T3_8.r T4_0.l T5_5.l ([0, 3180348682549599278, 3090584192631708710, 5, 3414456466667477898, 3036400585914981398, 3252037098294746270, 5, 3126182376053415110, 2865228770170641614, 3441003487540812870, 3108097806343085182, 3072402865755528374, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix753
  | decide +kernel

theorem ok_root_8_0_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_8.l T3_8.r T4_0.l T5_5.r suffix753 = some suffix754 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_8.l T3_8.r T4_0.l T5_5.r ([2811299958211222646] ++ tail) = some tail from by
      intro tail
      rfl) suffix754
  | decide +kernel

theorem ok_root_8_0_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_8.l T3_8.r T4_0.r T5_5.l suffix754 = some suffix755 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_8.l T3_8.r T4_0.r T5_5.l ([3359692420848737438] ++ tail) = some tail from by
      intro tail
      rfl) suffix755
  | decide +kernel

theorem ok_root_8_0_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_8.l T3_8.r T4_0.r T5_5.r suffix755 = some suffix756 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_8.l T3_8.r T4_0.r T5_5.r ([3044889176416722110] ++ tail) = some tail from by
      intro tail
      rfl) suffix756
  | decide +kernel

theorem ok_root_8_0_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_8.r T3_8.l T4_0.l T5_5.l suffix756 = some suffix756 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_8.r T3_8.l T4_0.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix756
  | decide +kernel

theorem ok_root_8_0_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_8.r T3_8.l T4_0.l T5_5.r suffix756 = some suffix756 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_8.r T3_8.l T4_0.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix756
  | decide +kernel

theorem ok_root_8_0_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_8.r T3_8.l T4_0.r T5_5.l suffix756 = some suffix756 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_8.r T3_8.l T4_0.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix756
  | decide +kernel

theorem ok_root_8_0_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_8.r T3_8.l T4_0.r T5_5.r suffix756 = some suffix756 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_8.r T3_8.l T4_0.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix756
  | decide +kernel

theorem ok_root_8_0_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_8.r T3_8.r T4_0.l T5_5.l suffix756 = some suffix757 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_8.r T3_8.r T4_0.l T5_5.l ([3197562894107811254] ++ tail) = some tail from by
      intro tail
      rfl) suffix757
  | decide +kernel

theorem ok_root_8_0_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_8.r T3_8.r T4_0.l T5_5.r suffix757 = some suffix758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_8.r T3_8.r T4_0.l T5_5.r ([3017806014557723934] ++ tail) = some tail from by
      intro tail
      rfl) suffix758
  | decide +kernel

theorem ok_root_8_0_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_8.r T3_8.r T4_0.r T5_5.l suffix758 = some suffix759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_8.r T3_8.r T4_0.r T5_5.l ([3134512533529721942] ++ tail) = some tail from by
      intro tail
      rfl) suffix759
  | decide +kernel

theorem ok_root_8_0_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_8.r T3_8.r T4_0.r T5_5.r suffix759 = some suffix760 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_8.r T3_8.r T4_0.r T5_5.r ([3143519861897182438] ++ tail) = some tail from by
      intro tail
      rfl) suffix760
  | decide +kernel

theorem ok_root_8_0_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_8.v).add T3_8.v).add T4_0.v).add T5_5.v) T1_9 T2_8 T3_8 T4_0 T5_5 suffix434 = some suffix760 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_8 T3_8 T4_0 T5_5 suffix435 = some suffix760
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix738)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix724)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix441)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix441)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix440)
            · exact ok_root_8_0_5_b0
            · exact ok_root_8_0_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix441)
            · exact ok_root_8_0_5_b2
            · exact ok_root_8_0_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix712)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix698)
            · exact ok_root_8_0_5_b4
            · exact ok_root_8_0_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix723)
            · exact ok_root_8_0_5_b6
            · exact ok_root_8_0_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix724)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix724)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix724)
            · exact ok_root_8_0_5_b8
            · exact ok_root_8_0_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix724)
            · exact ok_root_8_0_5_b10
            · exact ok_root_8_0_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix736)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix735)
            · exact ok_root_8_0_5_b12
            · exact ok_root_8_0_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix737)
            · exact ok_root_8_0_5_b14
            · exact ok_root_8_0_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix756)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix739)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix739)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix739)
            · exact ok_root_8_0_5_b16
            · exact ok_root_8_0_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix739)
            · exact ok_root_8_0_5_b18
            · exact ok_root_8_0_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix754)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix753)
            · exact ok_root_8_0_5_b20
            · exact ok_root_8_0_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix755)
            · exact ok_root_8_0_5_b22
            · exact ok_root_8_0_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix756)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix756)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix756)
            · exact ok_root_8_0_5_b24
            · exact ok_root_8_0_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix756)
            · exact ok_root_8_0_5_b26
            · exact ok_root_8_0_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix758)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix757)
            · exact ok_root_8_0_5_b28
            · exact ok_root_8_0_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix759)
            · exact ok_root_8_0_5_b30
            · exact ok_root_8_0_5_b31

theorem ok_root_8_0_6 : run_root_8_0 T5_6 suffix760 = some suffix763 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_6 ([0, 2379099804455148582, 2738794107227872334] ++ tail) = some tail from by
      intro tail
      rfl) suffix763
  | decide +kernel

theorem ok_root_8_0_7 : run_root_8_0 T5_7 suffix763 = some suffix763 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix763
  | decide +kernel

theorem ok_root_8_0_8 : run_root_8_0 T5_8 suffix763 = some suffix763 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix763
  | decide +kernel

theorem ok_root_8_0_9 : run_root_8_0 T5_9 suffix763 = some suffix763 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix763
  | decide +kernel

theorem ok_root_8_0_10 : run_root_8_0 T5_10 suffix763 = some suffix763 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix763
  | decide +kernel

theorem ok_root_8_0_11 : run_root_8_0 T5_11 suffix763 = some suffix763 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix763
  | decide +kernel

theorem ok_root_8_0 : run_root_8 T4_0 suffix110 = some suffix763 := by
  have h12 : allH [] run_root_8_0 suffix763 = some suffix763 := rfl
  have h11 := prepend (f := run_root_8_0) ok_root_8_0_11 h12
  have h10 := prepend (f := run_root_8_0) ok_root_8_0_10 h11
  have h9 := prepend (f := run_root_8_0) ok_root_8_0_9 h10
  have h8 := prepend (f := run_root_8_0) ok_root_8_0_8 h9
  have h7 := prepend (f := run_root_8_0) ok_root_8_0_7 h8
  have h6 := prepend (f := run_root_8_0) ok_root_8_0_6 h7
  have h5 := prepend (f := run_root_8_0) ok_root_8_0_5 h6
  have h4 := prepend (f := run_root_8_0) ok_root_8_0_4 h5
  have h3 := prepend (f := run_root_8_0) ok_root_8_0_3 h4
  have h2 := prepend (f := run_root_8_0) ok_root_8_0_2 h3
  have h1 := prepend (f := run_root_8_0) ok_root_8_0_1 h2
  have h0 := prepend (f := run_root_8_0) ok_root_8_0_0 h1
  exact h0

theorem ok_root_8_1 : run_root_8 T4_1 suffix763 = some suffix766 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([0, 3125505540697602762, 3089476915669531750] ++ tail) = some tail from by
      intro tail
      rfl) suffix766
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix766 = some suffix766 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix766
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix766 = some suffix766 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix766
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix766 = some suffix766 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix766
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix766 = some suffix766 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix766
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix766 = some suffix766 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix766
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix766 = some suffix766 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix766
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix766 = some suffix766 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix766
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix766 = some suffix766 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix766
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix766 = some suffix779 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([0, 4609233798577104450, 4600630235743913994, 0, 0, 3952645414532124302, 3952819790205767202, 0, 9, 4608889846977608838, 3897803911675559438, 2983697398125043398, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix779
  | decide +kernel

noncomputable def run_root_8_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_8.v).add T3_8.v).add T4_11.v).add v.v) T1_9 T2_8 T3_8 T4_11 v

theorem ok_root_8_11_0 : run_root_8_11 T5_0 suffix779 = some suffix779 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix779
  | decide +kernel

theorem ok_root_8_11_1 : run_root_8_11 T5_1 suffix779 = some suffix779 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix779
  | decide +kernel

theorem ok_root_8_11_2 : run_root_8_11 T5_2 suffix779 = some suffix779 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix779
  | decide +kernel

theorem ok_root_8_11_3 : run_root_8_11 T5_3 suffix779 = some suffix785 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_3 ([0, 4608600592077292946, 4609206444090578506, 4608608447888110526, 3815686011341146946, 4320728860101470674] ++ tail) = some tail from by
      intro tail
      rfl) suffix785
  | decide +kernel

theorem ok_root_8_11_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_9.l T2_8.l T3_8.l T4_11.l T5_4.l suffix786 = some suffix807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_9.l T2_8.l T3_8.l T4_11.l T5_4.l ([0, 21, 21, 21, 4609598793327225474, 21, 0, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 9, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix807
  | decide +kernel

theorem ok_root_8_11_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.r.v) T1_9.l T2_8.l T3_8.l T4_11.l T5_4.r suffix807 = some suffix880 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.r.v) T1_9.l T2_8.l T3_8.l T4_11.l T5_4.r ([0, 4075765794963889366, 4021722290617744026, 3296959350291045662, 0, 1147, 1147, 1147, 1147, 3484346258162966082, 0, 1147, 1147, 495, 495, 1147, 495, 495, 495, 1147, 1147, 1147, 1147, 1147, 1147, 495, 495, 1147, 1147, 495, 495, 1147, 1147, 1147, 1147, 0, 9, 495, 2756369434581933726, 1147, 1712449002710155262, 495, 495, 1147, 9, 495, 1147, 5, 495, 495, 1147, 2711632101978938966, 3607391467650264102, 3071463241420037910, 21, 4610011999731301422, 5, 0, 1147, 1147, 1147, 1147, 495, 1147, 1147, 1147, 0, 1147, 495, 5, 1147, 3733491506972081446, 3117034851153223070] ++ tail) = some tail from by
      intro tail
      rfl) suffix880
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_08
