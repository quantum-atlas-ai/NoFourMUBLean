import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_05.Part006

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_6_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.r.v).add T4_6.r.v).add T5_6.l.v) T1_10.r T2_5.l T3_8.r T4_6.r T5_6.l suffix7444 = some suffix7445 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.r.v).add T4_6.r.v).add T5_6.l.v) T1_10.r T2_5.l T3_8.r T4_6.r T5_6.l ([3629606636310135890] ++ tail) = some tail from by
      intro tail
      rfl) suffix7445
  | decide +kernel

theorem ok_root_8_6_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.r.v).add T4_6.r.v).add T5_6.r.v) T1_10.r T2_5.l T3_8.r T4_6.r T5_6.r suffix7445 = some suffix7468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.r.v).add T4_6.r.v).add T5_6.r.v) T1_10.r T2_5.l T3_8.r T4_6.r T5_6.r ([0, 3247091848525006426, 2229041675344103282, 3129998301439723050, 1950055984419170114, 2012939141715273954, 3737983426576132146, 2877796670138353946, 2715587970205092330, 3674933117935323170, 2679638372710058258, 2535523150048045634, 3864057699808223558, 2598573528374260166, 3710961786974666934, 2265307250836509014, 2175235137538872706, 3791270030484931906, 3390951040247317682, 3093950958836434770, 3782350792344798434, 3210982977281270810, 2859781447935018842] ++ tail) = some tail from by
      intro tail
      rfl) suffix7468
  | decide +kernel

theorem ok_root_8_6_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.l.v).add T4_6.l.v).add T5_6.l.v) T1_10.r T2_5.r T3_8.l T4_6.l T5_6.l suffix7468 = some suffix7469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.l.v).add T4_6.l.v).add T5_6.l.v) T1_10.r T2_5.r T3_8.l T4_6.l T5_6.l ([3871811456569787954] ++ tail) = some tail from by
      intro tail
      rfl) suffix7469
  | decide +kernel

theorem ok_root_8_6_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.l.v).add T4_6.l.v).add T5_6.r.v) T1_10.r T2_5.r T3_8.l T4_6.l T5_6.r suffix7469 = some suffix7561 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.l.v).add T4_6.l.v).add T5_6.r.v) T1_10.r T2_5.r T3_8.l T4_6.l T5_6.r ([0, 4610085213393462946, 0, 1151, 1151, 1151, 1151, 1151, 1151, 4133543600935987538, 4610085385418327634, 0, 603, 603, 1151, 1151, 603, 603, 603, 603, 1151, 1151, 1151, 1151, 1151, 603, 1151, 1151, 603, 603, 1151, 603, 603, 603, 603, 603, 1151, 1151, 603, 603, 1151, 603, 4142374879315380330, 0, 1151, 1151, 1151, 603, 603, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 603, 603, 1151, 1151, 1151, 1151, 1151, 1151, 4609434534764636418, 4096965049096432274, 4608827647955747582, 4609504775428178758, 0, 603, 1151, 603, 603, 603, 603, 21, 603, 1151, 603, 603, 4078730749126018546, 0, 603, 603, 1151, 1151, 1151, 1151, 603, 4608801131053295098, 4033290132598310906] ++ tail) = some tail from by
      intro tail
      rfl) suffix7561
  | decide +kernel

theorem ok_root_8_6_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.l.v).add T4_6.r.v).add T5_6.l.v) T1_10.r T2_5.r T3_8.l T4_6.r T5_6.l suffix7561 = some suffix7561 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.l.v).add T4_6.r.v).add T5_6.l.v) T1_10.r T2_5.r T3_8.l T4_6.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7561
  | decide +kernel

theorem ok_root_8_6_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.l.v).add T4_6.r.v).add T5_6.r.v) T1_10.r T2_5.r T3_8.l T4_6.r T5_6.r suffix7561 = some suffix7564 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.l.v).add T4_6.r.v).add T5_6.r.v) T1_10.r T2_5.r T3_8.l T4_6.r T5_6.r ([0, 3647752975094377138, 3619825381129078714] ++ tail) = some tail from by
      intro tail
      rfl) suffix7564
  | decide +kernel

theorem ok_root_8_6_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.r.v).add T4_6.l.v).add T5_6.l.v) T1_10.r T2_5.r T3_8.r T4_6.l T5_6.l suffix7564 = some suffix7565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.r.v).add T4_6.l.v).add T5_6.l.v) T1_10.r T2_5.r T3_8.r T4_6.l T5_6.l ([4052232519030375770] ++ tail) = some tail from by
      intro tail
      rfl) suffix7565
  | decide +kernel

theorem ok_root_8_6_6_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.l.l T5_6.r.l suffix7566 = some suffix7567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.l.l T5_6.r.l ([4610173526921385474] ++ tail) = some tail from by
      intro tail
      rfl) suffix7567
  | decide +kernel

theorem ok_root_8_6_6_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.l.l T5_6.r.r suffix7567 = some suffix7600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.l.l T5_6.r.r ([0, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603] ++ tail) = some tail from by
      intro tail
      rfl) suffix7600
  | decide +kernel

theorem ok_root_8_6_6_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.l.r T5_6.r.l suffix7600 = some suffix7601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.l.r T5_6.r.l ([4250566823672744010] ++ tail) = some tail from by
      intro tail
      rfl) suffix7601
  | decide +kernel

theorem ok_root_8_6_6_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.l.r T5_6.r.r suffix7601 = some suffix7634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_6.l.r T5_6.r.r ([0, 603, 603, 1151, 603, 603, 603, 603, 603, 1151, 603, 1151, 1151, 603, 603, 1151, 1151, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 1151, 1151, 603, 603, 1151, 603] ++ tail) = some tail from by
      intro tail
      rfl) suffix7634
  | decide +kernel

theorem ok_root_8_6_6_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.l.l T5_6.r.l suffix7634 = some suffix7635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.l.l T5_6.r.l ([4610296844189808042] ++ tail) = some tail from by
      intro tail
      rfl) suffix7635
  | decide +kernel

theorem ok_root_8_6_6_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.l.l T5_6.r.r suffix7635 = some suffix7668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.l.l T5_6.r.r ([0, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 103, 603, 603] ++ tail) = some tail from by
      intro tail
      rfl) suffix7668
  | decide +kernel

theorem ok_root_8_6_6_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.l.r T5_6.r.l suffix7668 = some suffix7669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.l.r T5_6.r.l ([4385824346259388442] ++ tail) = some tail from by
      intro tail
      rfl) suffix7669
  | decide +kernel

theorem ok_root_8_6_6_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.l.r T5_6.r.r suffix7669 = some suffix7702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_6.l.r T5_6.r.r ([0, 603, 603, 603, 603, 603, 603, 983, 603, 603, 603, 1347, 603, 983, 603, 983, 983, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 983, 603] ++ tail) = some tail from by
      intro tail
      rfl) suffix7702
  | decide +kernel

theorem ok_root_8_6_6_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.l.l T5_6.r.l suffix7702 = some suffix7703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.l.l T5_6.r.l ([4609997373300078690] ++ tail) = some tail from by
      intro tail
      rfl) suffix7703
  | decide +kernel

theorem ok_root_8_6_6_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.l.l T5_6.r.r suffix7703 = some suffix7704 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.l.l T5_6.r.r ([4609566656732756146] ++ tail) = some tail from by
      intro tail
      rfl) suffix7704
  | decide +kernel

theorem ok_root_8_6_6_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.l.r T5_6.r.l suffix7704 = some suffix7704 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.l.r T5_6.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7704
  | decide +kernel

theorem ok_root_8_6_6_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.l.r T5_6.r.r suffix7704 = some suffix7705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_6.l.r T5_6.r.r ([4205156993445362338] ++ tail) = some tail from by
      intro tail
      rfl) suffix7705
  | decide +kernel

theorem ok_root_8_6_6_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.l.l T5_6.r.l suffix7705 = some suffix7706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.l.l T5_6.r.l ([4610111920186570794] ++ tail) = some tail from by
      intro tail
      rfl) suffix7706
  | decide +kernel

theorem ok_root_8_6_6_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.l.l T5_6.r.r suffix7706 = some suffix7707 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.l.l T5_6.r.r ([4609769156009793634] ++ tail) = some tail from by
      intro tail
      rfl) suffix7707
  | decide +kernel

theorem ok_root_8_6_6_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.l.r T5_6.r.l suffix7707 = some suffix7708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.l.r T5_6.r.l ([4286349330556197306] ++ tail) = some tail from by
      intro tail
      rfl) suffix7708
  | decide +kernel

theorem ok_root_8_6_6_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.l.r T5_6.r.r suffix7708 = some suffix7709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_6.l.r T5_6.r.r ([4340445302357506730] ++ tail) = some tail from by
      intro tail
      rfl) suffix7709
  | decide +kernel

theorem ok_root_8_6_6_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.l.l T5_6.r.l suffix7709 = some suffix7710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.l.l T5_6.r.l ([4609619287963386590] ++ tail) = some tail from by
      intro tail
      rfl) suffix7710
  | decide +kernel

theorem ok_root_8_6_6_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.l.l T5_6.r.r suffix7710 = some suffix7741 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.l.l T5_6.r.r ([0, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603] ++ tail) = some tail from by
      intro tail
      rfl) suffix7741
  | decide +kernel

theorem ok_root_8_6_6_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.l.r T5_6.r.l suffix7741 = some suffix7742 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.l.r T5_6.r.l ([4168881906678171026] ++ tail) = some tail from by
      intro tail
      rfl) suffix7742
  | decide +kernel

theorem ok_root_8_6_6_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.l.r T5_6.r.r suffix7742 = some suffix7773 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_6.l.r T5_6.r.r ([0, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 1151, 603, 603, 603, 603, 603, 603, 603, 13, 603, 603, 603, 603, 603, 603, 1151, 603, 603, 13, 603] ++ tail) = some tail from by
      intro tail
      rfl) suffix7773
  | decide +kernel

theorem ok_root_8_6_6_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.l.l T5_6.r.l suffix7773 = some suffix7774 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.l.l T5_6.r.l ([4609786559860081262] ++ tail) = some tail from by
      intro tail
      rfl) suffix7774
  | decide +kernel

theorem ok_root_8_6_6_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.l.l T5_6.r.r suffix7774 = some suffix7807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.l.l T5_6.r.r ([0, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603] ++ tail) = some tail from by
      intro tail
      rfl) suffix7807
  | decide +kernel

theorem ok_root_8_6_6_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.l.r T5_6.r.l suffix7807 = some suffix7808 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.l.r T5_6.r.l ([4286107438552646938] ++ tail) = some tail from by
      intro tail
      rfl) suffix7808
  | decide +kernel

theorem ok_root_8_6_6_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.l.r T5_6.r.r suffix7808 = some suffix7841 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_6.l.r T5_6.r.r ([0, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603] ++ tail) = some tail from by
      intro tail
      rfl) suffix7841
  | decide +kernel

theorem ok_root_8_6_6_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.l.l T5_6.r.l suffix7841 = some suffix7841 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.l.l T5_6.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7841
  | decide +kernel

theorem ok_root_8_6_6_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.l.l T5_6.r.r suffix7841 = some suffix7842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.l.l T5_6.r.r ([4608950836550493586] ++ tail) = some tail from by
      intro tail
      rfl) suffix7842
  | decide +kernel

theorem ok_root_8_6_6_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.l.r T5_6.r.l suffix7842 = some suffix7842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.l.r T5_6.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7842
  | decide +kernel

theorem ok_root_8_6_6_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.l.r T5_6.r.r suffix7842 = some suffix7843 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_6.l.r T5_6.r.r ([4132448489405171650] ++ tail) = some tail from by
      intro tail
      rfl) suffix7843
  | decide +kernel

theorem ok_root_8_6_6_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.l.l T5_6.r.l suffix7843 = some suffix7843 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.l.l T5_6.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7843
  | decide +kernel

theorem ok_root_8_6_6_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.l.l T5_6.r.r suffix7843 = some suffix7844 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.l.l T5_6.r.r ([4609188485764461866] ++ tail) = some tail from by
      intro tail
      rfl) suffix7844
  | decide +kernel

theorem ok_root_8_6_6_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.l.r T5_6.r.l suffix7844 = some suffix7844 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.l.r T5_6.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7844
  | decide +kernel

theorem ok_root_8_6_6_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.l.r T5_6.r.r suffix7844 = some suffix7845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_6.l.r T5_6.r.r ([4240684414210885490] ++ tail) = some tail from by
      intro tail
      rfl) suffix7845
  | decide +kernel

theorem ok_root_8_6_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.r.v).add T4_6.l.v).add T5_6.r.v) T1_10.r T2_5.r T3_8.r T4_6.l T5_6.r suffix7565 = some suffix7845 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_5.r T3_8.r T4_6.l T5_6.r suffix7566 = some suffix7845
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7709)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7702)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7634)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7600)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7567)
            · exact ok_root_8_6_6_b29_b0
            · exact ok_root_8_6_6_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7601)
            · exact ok_root_8_6_6_b29_b2
            · exact ok_root_8_6_6_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7668)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7635)
            · exact ok_root_8_6_6_b29_b4
            · exact ok_root_8_6_6_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7669)
            · exact ok_root_8_6_6_b29_b6
            · exact ok_root_8_6_6_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7705)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7704)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7703)
            · exact ok_root_8_6_6_b29_b8
            · exact ok_root_8_6_6_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7704)
            · exact ok_root_8_6_6_b29_b10
            · exact ok_root_8_6_6_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7707)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7706)
            · exact ok_root_8_6_6_b29_b12
            · exact ok_root_8_6_6_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7708)
            · exact ok_root_8_6_6_b29_b14
            · exact ok_root_8_6_6_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7841)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7773)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7741)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7710)
            · exact ok_root_8_6_6_b29_b16
            · exact ok_root_8_6_6_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7742)
            · exact ok_root_8_6_6_b29_b18
            · exact ok_root_8_6_6_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7807)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7774)
            · exact ok_root_8_6_6_b29_b20
            · exact ok_root_8_6_6_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7808)
            · exact ok_root_8_6_6_b29_b22
            · exact ok_root_8_6_6_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7843)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7842)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7841)
            · exact ok_root_8_6_6_b29_b24
            · exact ok_root_8_6_6_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7842)
            · exact ok_root_8_6_6_b29_b26
            · exact ok_root_8_6_6_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7844)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7843)
            · exact ok_root_8_6_6_b29_b28
            · exact ok_root_8_6_6_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7844)
            · exact ok_root_8_6_6_b29_b30
            · exact ok_root_8_6_6_b29_b31

theorem ok_root_8_6_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.r.v).add T4_6.r.v).add T5_6.l.v) T1_10.r T2_5.r T3_8.r T4_6.r T5_6.l suffix7845 = some suffix7845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.r.v).add T4_6.r.v).add T5_6.l.v) T1_10.r T2_5.r T3_8.r T4_6.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7845
  | decide +kernel

theorem ok_root_8_6_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.r.v).add T4_6.r.v).add T5_6.r.v) T1_10.r T2_5.r T3_8.r T4_6.r T5_6.r suffix7845 = some suffix7862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.r.v).add T4_6.r.v).add T5_6.r.v) T1_10.r T2_5.r T3_8.r T4_6.r T5_6.r ([0, 3782456344697112994, 3584808133569800946, 3238083893229751122, 3845594700544453042, 3485781821631204098, 3111983189730298770, 3683183638789614442, 3737341183644461986, 13, 3583858156920506266, 13, 3781946172258289474, 3336503225039029862, 3237441625108072682, 13, 3691685063660423426] ++ tail) = some tail from by
      intro tail
      rfl) suffix7862
  | decide +kernel

theorem ok_root_8_6_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_8.v).add T4_6.v).add T5_6.v) T1_10 T2_5 T3_8 T4_6 T5_6 suffix6097 = some suffix7862 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_5 T3_8 T4_6 T5_6 suffix6098 = some suffix7862
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6888)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6679)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6312)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6310)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6107)
            · exact ok_root_8_6_6_b0
            · exact ok_root_8_6_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6311)
            · exact ok_root_8_6_6_b2
            · exact ok_root_8_6_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6672)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6317)
            · exact ok_root_8_6_6_b4
            · exact ok_root_8_6_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6672)
            · exact ok_root_8_6_6_b6
            · exact ok_root_8_6_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6740)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6739)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6680)
            · exact ok_root_8_6_6_b8
            · exact ok_root_8_6_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6739)
            · exact ok_root_8_6_6_b10
            · exact ok_root_8_6_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6885)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6741)
            · exact ok_root_8_6_6_b12
            · exact ok_root_8_6_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6885)
            · exact ok_root_8_6_6_b14
            · exact ok_root_8_6_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7468)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7068)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7060)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6889)
            · exact ok_root_8_6_6_b16
            · exact ok_root_8_6_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7061)
            · exact ok_root_8_6_6_b18
            · exact ok_root_8_6_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7444)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7069)
            · exact ok_root_8_6_6_b20
            · exact ok_root_8_6_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7445)
            · exact ok_root_8_6_6_b22
            · exact ok_root_8_6_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7564)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7561)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7469)
            · exact ok_root_8_6_6_b24
            · exact ok_root_8_6_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7561)
            · exact ok_root_8_6_6_b26
            · exact ok_root_8_6_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7565)
            · exact ok_root_8_6_6_b28
            · exact ok_root_8_6_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7845)
            · exact ok_root_8_6_6_b30
            · exact ok_root_8_6_6_b31

theorem ok_root_8_6_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_6.l.v).add T5_7.l.v) T1_10.l T2_5.l T3_8.l T4_6.l T5_7.l suffix7863 = some suffix7974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_6.l.v).add T5_7.l.v) T1_10.l T2_5.l T3_8.l T4_6.l T5_7.l ([0, 9, 9, 0, 655, 655, 655, 655, 655, 655, 9, 655, 655, 655, 655, 655, 655, 9, 9, 9, 0, 603, 9, 603, 603, 655, 603, 9, 603, 603, 603, 603, 603, 603, 603, 603, 439606245103933658, 9, 0, 1151, 1151, 9, 1151, 1151, 1151, 1151, 1151, 9, 9, 0, 1151, 655, 1151, 603, 655, 603, 655, 655, 655, 1151, 1151, 603, 655, 655, 655, 603, 1151, 603, 1151, 603, 603, 603, 603, 603, 655, 1151, 1151, 603, 603, 603, 603, 0, 655, 655, 655, 655, 655, 655, 655, 655, 655, 1151, 655, 655, 655, 655, 0, 1151, 1151, 1151, 1151, 603, 1151, 1151, 1151, 1151, 603, 1151, 1151, 1151, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7974
  | decide +kernel

theorem ok_root_8_6_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_6.l.v).add T5_7.r.v) T1_10.l T2_5.l T3_8.l T4_6.l T5_7.r suffix7974 = some suffix7975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_6.l.v).add T5_7.r.v) T1_10.l T2_5.l T3_8.l T4_6.l T5_7.r ([1460440849476110846] ++ tail) = some tail from by
      intro tail
      rfl) suffix7975
  | decide +kernel

theorem ok_root_8_6_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_6.r.v).add T5_7.l.v) T1_10.l T2_5.l T3_8.l T4_6.r T5_7.l suffix7975 = some suffix7977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_6.r.v).add T5_7.l.v) T1_10.l T2_5.l T3_8.l T4_6.r T5_7.l ([0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7977
  | decide +kernel

theorem ok_root_8_6_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_6.r.v).add T5_7.r.v) T1_10.l T2_5.l T3_8.l T4_6.r T5_7.r suffix7977 = some suffix7977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_6.r.v).add T5_7.r.v) T1_10.l T2_5.l T3_8.l T4_6.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7977
  | decide +kernel

theorem ok_root_8_6_7_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_6.l.l T5_7.l.l suffix7978 = some suffix7979 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_6.l.l T5_7.l.l ([1255276038475762266] ++ tail) = some tail from by
      intro tail
      rfl) suffix7979
  | decide +kernel

theorem ok_root_8_6_7_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_6.l.l T5_7.l.r suffix7979 = some suffix7980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_6.l.l T5_7.l.r ([493930623550802610] ++ tail) = some tail from by
      intro tail
      rfl) suffix7980
  | decide +kernel

theorem ok_root_8_6_7_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_6.l.r T5_7.l.l suffix7980 = some suffix7981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_6.l.r T5_7.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7981
  | decide +kernel

theorem ok_root_8_6_7_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_6.l.r T5_7.l.r suffix7981 = some suffix7981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_6.l.r T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7981
  | decide +kernel

theorem ok_root_8_6_7_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.l T2_5.l.l T3_8.r.r T4_6.l.l T5_7.l.l suffix7981 = some suffix7982 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.l T2_5.l.l T3_8.r.r T4_6.l.l T5_7.l.l ([809573826037344858] ++ tail) = some tail from by
      intro tail
      rfl) suffix7982
  | decide +kernel

theorem ok_root_8_6_7_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.l T2_5.l.l T3_8.r.r T4_6.l.l T5_7.l.r suffix7982 = some suffix7983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.l T2_5.l.l T3_8.r.r T4_6.l.l T5_7.l.r ([7585999080143498] ++ tail) = some tail from by
      intro tail
      rfl) suffix7983
  | decide +kernel

theorem ok_root_8_6_7_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.l T2_5.l.l T3_8.r.r T4_6.l.r T5_7.l.l suffix7983 = some suffix7984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.l T2_5.l.l T3_8.r.r T4_6.l.r T5_7.l.l ([1219471215411260202] ++ tail) = some tail from by
      intro tail
      rfl) suffix7984
  | decide +kernel

theorem ok_root_8_6_7_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.l T2_5.l.l T3_8.r.r T4_6.l.r T5_7.l.r suffix7984 = some suffix7984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.l T2_5.l.l T3_8.r.r T4_6.l.r T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7984
  | decide +kernel

theorem ok_root_8_6_7_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.l T2_5.l.r T3_8.r.l T4_6.l.l T5_7.l.l suffix7984 = some suffix8016 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.l T2_5.l.r T3_8.r.l T4_6.l.l T5_7.l.l ([0, 655, 655, 9, 655, 655, 9, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655] ++ tail) = some tail from by
      intro tail
      rfl) suffix8016
  | decide +kernel

theorem ok_root_8_6_7_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.l T2_5.l.r T3_8.r.l T4_6.l.l T5_7.l.r suffix8016 = some suffix8017 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.l T2_5.l.r T3_8.r.l T4_6.l.l T5_7.l.r ([1070303182995262402] ++ tail) = some tail from by
      intro tail
      rfl) suffix8017
  | decide +kernel

theorem ok_root_8_6_7_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.l T2_5.l.r T3_8.r.l T4_6.l.r T5_7.l.l suffix8017 = some suffix8018 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.l T2_5.l.r T3_8.r.l T4_6.l.r T5_7.l.l ([1885950840106191810] ++ tail) = some tail from by
      intro tail
      rfl) suffix8018
  | decide +kernel

theorem ok_root_8_6_7_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.l T2_5.l.r T3_8.r.l T4_6.l.r T5_7.l.r suffix8018 = some suffix8019 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.l T2_5.l.r T3_8.r.l T4_6.l.r T5_7.l.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix8019
  | decide +kernel

theorem ok_root_8_6_7_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.l T2_5.l.r T3_8.r.r T4_6.l.l T5_7.l.l suffix8019 = some suffix8045 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.l T2_5.l.r T3_8.r.r T4_6.l.l T5_7.l.l ([0, 655, 655, 9, 655, 655, 983, 655, 983, 655, 655, 655, 983, 655, 983, 655, 983, 983, 655, 655, 655, 655, 655, 655, 983, 655] ++ tail) = some tail from by
      intro tail
      rfl) suffix8045
  | decide +kernel

theorem ok_root_8_6_7_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.l T2_5.l.r T3_8.r.r T4_6.l.l T5_7.l.r suffix8045 = some suffix8046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.l T2_5.l.r T3_8.r.r T4_6.l.l T5_7.l.r ([511989079834315790] ++ tail) = some tail from by
      intro tail
      rfl) suffix8046
  | decide +kernel

theorem ok_root_8_6_7_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.l T2_5.l.r T3_8.r.r T4_6.l.r T5_7.l.l suffix8046 = some suffix8047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.l T2_5.l.r T3_8.r.r T4_6.l.r T5_7.l.l ([1651878094591478822] ++ tail) = some tail from by
      intro tail
      rfl) suffix8047
  | decide +kernel

theorem ok_root_8_6_7_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.l T2_5.l.r T3_8.r.r T4_6.l.r T5_7.l.r suffix8047 = some suffix8048 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.l T2_5.l.r T3_8.r.r T4_6.l.r T5_7.l.r ([980617862058503214] ++ tail) = some tail from by
      intro tail
      rfl) suffix8048
  | decide +kernel

theorem ok_root_8_6_7_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.r T2_5.l.l T3_8.r.l T4_6.l.l T5_7.l.l suffix8048 = some suffix8075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.r T2_5.l.l T3_8.r.l T4_6.l.l T5_7.l.l ([0, 603, 603, 603, 603, 603, 603, 603, 9, 603, 603, 603, 43790382750890834, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603] ++ tail) = some tail from by
      intro tail
      rfl) suffix8075
  | decide +kernel

theorem ok_root_8_6_7_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.r T2_5.l.l T3_8.r.l T4_6.l.l T5_7.l.r suffix8075 = some suffix8076 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.r T2_5.l.l T3_8.r.l T4_6.l.l T5_7.l.r ([7252013942823034] ++ tail) = some tail from by
      intro tail
      rfl) suffix8076
  | decide +kernel

theorem ok_root_8_6_7_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.r T2_5.l.l T3_8.r.l T4_6.l.r T5_7.l.l suffix8076 = some suffix8077 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.r T2_5.l.l T3_8.r.l T4_6.l.r T5_7.l.l ([1273523215623031178] ++ tail) = some tail from by
      intro tail
      rfl) suffix8077
  | decide +kernel

theorem ok_root_8_6_7_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.r T2_5.l.l T3_8.r.l T4_6.l.r T5_7.l.r suffix8077 = some suffix8078 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.r T2_5.l.l T3_8.r.l T4_6.l.r T5_7.l.r ([503148671340231186] ++ tail) = some tail from by
      intro tail
      rfl) suffix8078
  | decide +kernel

theorem ok_root_8_6_7_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.r T2_5.l.l T3_8.r.r T4_6.l.l T5_7.l.l suffix8078 = some suffix8103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.l.r T2_5.l.l T3_8.r.r T4_6.l.l T5_7.l.l ([0, 603, 61875072695122778, 603, 655, 603, 7699996035128106, 983, 7216383405619490, 983, 7629593090595570, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603] ++ tail) = some tail from by
      intro tail
      rfl) suffix8103
  | decide +kernel

theorem ok_root_8_6_7_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.r T2_5.l.l T3_8.r.r T4_6.l.l T5_7.l.r suffix8103 = some suffix8104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.l.r T2_5.l.l T3_8.r.r T4_6.l.l T5_7.l.r ([7216615375828986] ++ tail) = some tail from by
      intro tail
      rfl) suffix8104
  | decide +kernel

theorem ok_root_8_6_7_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.r T2_5.l.l T3_8.r.r T4_6.l.r T5_7.l.l suffix8104 = some suffix8105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.l.r T2_5.l.l T3_8.r.r T4_6.l.r T5_7.l.l ([836832527471487378] ++ tail) = some tail from by
      intro tail
      rfl) suffix8105
  | decide +kernel

theorem ok_root_8_6_7_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.r T2_5.l.l T3_8.r.r T4_6.l.r T5_7.l.r suffix8105 = some suffix8106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.l.r T2_5.l.l T3_8.r.r T4_6.l.r T5_7.l.r ([7796821803129354] ++ tail) = some tail from by
      intro tail
      rfl) suffix8106
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_05
