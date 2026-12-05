import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell08_01.Part006

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_10_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.l.v).add T4_10.r.v).add T5_8.l.v) T1_8.r T2_1.l T3_2.l T4_10.r T5_8.l suffix7653 = some suffix7654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.l.v).add T4_10.r.v).add T5_8.l.v) T1_8.r T2_1.l T3_2.l T4_10.r T5_8.l ([1615850547406982066] ++ tail) = some tail from by
      intro tail
      rfl) suffix7654
  | decide +kernel

theorem ok_root_2_10_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.l.v).add T4_10.r.v).add T5_8.r.v) T1_8.r T2_1.l T3_2.l T4_10.r T5_8.r suffix7654 = some suffix7655 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.l.v).add T4_10.r.v).add T5_8.r.v) T1_8.r T2_1.l T3_2.l T4_10.r T5_8.r ([1678865964319382926] ++ tail) = some tail from by
      intro tail
      rfl) suffix7655
  | decide +kernel

theorem ok_root_2_10_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.r.v).add T4_10.l.v).add T5_8.l.v) T1_8.r T2_1.l T3_2.r T4_10.l T5_8.l suffix7655 = some suffix7656 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.r.v).add T4_10.l.v).add T5_8.l.v) T1_8.r T2_1.l T3_2.r T4_10.l T5_8.l ([8311737168537938] ++ tail) = some tail from by
      intro tail
      rfl) suffix7656
  | decide +kernel

theorem ok_root_2_10_8_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.l T2_1.l.l T3_2.r.l T4_10.l.l T5_8.r.l suffix7657 = some suffix7685 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.l T2_1.l.l T3_2.r.l T4_10.l.l T5_8.r.l ([0, 21, 551, 612489003885028922, 551, 21, 551, 21, 551, 551, 551, 551, 551, 551, 551, 551, 551, 21, 21, 21, 551, 551, 551, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix7685
  | decide +kernel

theorem ok_root_2_10_8_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.l T2_1.l.l T3_2.r.l T4_10.l.l T5_8.r.r suffix7685 = some suffix7718 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.l T2_1.l.l T3_2.r.l T4_10.l.l T5_8.r.r ([0, 551, 1455, 551, 1455, 551, 1455, 551, 551, 551, 551, 551, 551, 299, 299, 551, 299, 1455, 1455, 1455, 1455, 1455, 1455, 551, 1455, 551, 551, 551, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix7718
  | decide +kernel

theorem ok_root_2_10_8_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.l T2_1.l.l T3_2.r.l T4_10.l.r T5_8.r.l suffix7718 = some suffix7719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.l T2_1.l.l T3_2.r.l T4_10.l.r T5_8.r.l ([917542449576037058] ++ tail) = some tail from by
      intro tail
      rfl) suffix7719
  | decide +kernel

theorem ok_root_2_10_8_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.l T2_1.l.l T3_2.r.l T4_10.l.r T5_8.r.r suffix7719 = some suffix7752 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.l T2_1.l.l T3_2.r.l T4_10.l.r T5_8.r.r ([0, 2631121926017260646, 1455, 3090730988972546714, 3126156884822727642, 551, 2756307510347439598, 3135714311742167642, 3162132965396323266, 551, 551, 551, 551, 551, 551, 551, 551, 591390842624929790, 1522601875764887550, 1973759459909967454, 2423111497983991598, 303072741716021246, 1423443613606514686, 1937638552963677718, 2422988490112245550, 551, 551, 551, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix7752
  | decide +kernel

theorem ok_root_2_10_8_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.l T2_1.l.l T3_2.r.r T4_10.l.l T5_8.r.l suffix7752 = some suffix7764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.l T2_1.l.l T3_2.r.r T4_10.l.l T5_8.r.l ([0, 21, 21, 551, 551, 551, 551, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix7764
  | decide +kernel

theorem ok_root_2_10_8_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.l T2_1.l.l T3_2.r.r T4_10.l.l T5_8.r.r suffix7764 = some suffix7793 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.l T2_1.l.l T3_2.r.r T4_10.l.l T5_8.r.r ([0, 21, 299, 551, 1621303024780541806, 21, 299, 21, 1441159108355075878, 299, 299, 299, 299, 299, 299, 299, 299, 21, 21, 21, 21, 551, 551, 551, 551, 551, 299, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix7793
  | decide +kernel

theorem ok_root_2_10_8_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.l T2_1.l.l T3_2.r.r T4_10.l.r T5_8.r.l suffix7793 = some suffix7794 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.l T2_1.l.l T3_2.r.r T4_10.l.r T5_8.r.l ([782135393835960674] ++ tail) = some tail from by
      intro tail
      rfl) suffix7794
  | decide +kernel

theorem ok_root_2_10_8_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.l T2_1.l.l T3_2.r.r T4_10.l.r T5_8.r.r suffix7794 = some suffix7825 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.l T2_1.l.l T3_2.r.r T4_10.l.r T5_8.r.r ([0, 2549872861363837958, 2720182059367710182, 3180715243852536338, 3198109063141399458, 2441786624842046338, 2639117334735936934, 3225069182710193034, 551, 299, 551, 551, 551, 299, 551, 551, 5809027046576030, 1270233385588117502, 1919690125085048070, 2395923014903488238, 21, 1076499574187929598, 2332872723115761302, 551, 551, 551, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix7825
  | decide +kernel

theorem ok_root_2_10_8_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.l T2_1.l.r T3_2.r.l T4_10.l.l T5_8.r.l suffix7825 = some suffix7858 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.l T2_1.l.r T3_2.r.l T4_10.l.l T5_8.r.l ([0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix7858
  | decide +kernel

theorem ok_root_2_10_8_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.l T2_1.l.r T3_2.r.l T4_10.l.l T5_8.r.r suffix7858 = some suffix7891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.l T2_1.l.r T3_2.r.l T4_10.l.l T5_8.r.r ([0, 551, 299, 551, 551, 299, 299, 299, 299, 551, 299, 551, 551, 299, 299, 299, 299, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 299, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix7891
  | decide +kernel

theorem ok_root_2_10_8_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.l T2_1.l.r T3_2.r.l T4_10.l.r T5_8.r.l suffix7891 = some suffix7892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.l T2_1.l.r T3_2.r.l T4_10.l.r T5_8.r.l ([1841373653713323850] ++ tail) = some tail from by
      intro tail
      rfl) suffix7892
  | decide +kernel

theorem ok_root_2_10_8_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.l T2_1.l.r T3_2.r.l T4_10.l.r T5_8.r.r suffix7892 = some suffix7925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.l T2_1.l.r T3_2.r.l T4_10.l.r T5_8.r.r ([0, 551, 551, 551, 551, 551, 299, 551, 551, 551, 551, 551, 551, 551, 299, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix7925
  | decide +kernel

theorem ok_root_2_10_8_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.l T2_1.l.r T3_2.r.r T4_10.l.l T5_8.r.l suffix7925 = some suffix7926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.l T2_1.l.r T3_2.r.r T4_10.l.l T5_8.r.l ([8457406206120978] ++ tail) = some tail from by
      intro tail
      rfl) suffix7926
  | decide +kernel

theorem ok_root_2_10_8_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.l T2_1.l.r T3_2.r.r T4_10.l.l T5_8.r.r suffix7926 = some suffix7959 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.l T2_1.l.r T3_2.r.r T4_10.l.l T5_8.r.r ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 551, 299, 551, 299, 299, 299, 551, 299, 299, 299, 551, 299, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix7959
  | decide +kernel

theorem ok_root_2_10_8_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.l T2_1.l.r T3_2.r.r T4_10.l.r T5_8.r.l suffix7959 = some suffix7960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.l T2_1.l.r T3_2.r.r T4_10.l.r T5_8.r.l ([1643180394974946714] ++ tail) = some tail from by
      intro tail
      rfl) suffix7960
  | decide +kernel

theorem ok_root_2_10_8_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.l T2_1.l.r T3_2.r.r T4_10.l.r T5_8.r.r suffix7960 = some suffix7993 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.l T2_1.l.r T3_2.r.r T4_10.l.r T5_8.r.r ([0, 299, 299, 551, 551, 299, 299, 551, 299, 299, 299, 551, 299, 299, 299, 551, 299, 551, 551, 551, 551, 551, 299, 551, 551, 551, 299, 551, 551, 551, 299, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix7993
  | decide +kernel

theorem ok_root_2_10_8_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.r T2_1.l.l T3_2.r.l T4_10.l.l T5_8.r.l suffix7993 = some suffix7994 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.r T2_1.l.l T3_2.r.l T4_10.l.l T5_8.r.l ([7698979490843274] ++ tail) = some tail from by
      intro tail
      rfl) suffix7994
  | decide +kernel

theorem ok_root_2_10_8_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.r T2_1.l.l T3_2.r.l T4_10.l.l T5_8.r.r suffix7994 = some suffix7995 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.r T2_1.l.l T3_2.r.l T4_10.l.l T5_8.r.r ([7056504560323702] ++ tail) = some tail from by
      intro tail
      rfl) suffix7995
  | decide +kernel

theorem ok_root_2_10_8_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.r T2_1.l.l T3_2.r.l T4_10.l.r T5_8.r.l suffix7995 = some suffix7996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.r T2_1.l.l T3_2.r.l T4_10.l.r T5_8.r.l ([7941687265995658] ++ tail) = some tail from by
      intro tail
      rfl) suffix7996
  | decide +kernel

theorem ok_root_2_10_8_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.r T2_1.l.l T3_2.r.l T4_10.l.r T5_8.r.r suffix7996 = some suffix7997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.r T2_1.l.l T3_2.r.l T4_10.l.r T5_8.r.r ([6978258224639606] ++ tail) = some tail from by
      intro tail
      rfl) suffix7997
  | decide +kernel

theorem ok_root_2_10_8_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.r T2_1.l.l T3_2.r.r T4_10.l.l T5_8.r.l suffix7997 = some suffix7998 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.r T2_1.l.l T3_2.r.r T4_10.l.l T5_8.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix7998
  | decide +kernel

theorem ok_root_2_10_8_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.r T2_1.l.l T3_2.r.r T4_10.l.l T5_8.r.r suffix7998 = some suffix7999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.r T2_1.l.l T3_2.r.r T4_10.l.l T5_8.r.r ([6863231090830242] ++ tail) = some tail from by
      intro tail
      rfl) suffix7999
  | decide +kernel

theorem ok_root_2_10_8_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.r T2_1.l.l T3_2.r.r T4_10.l.r T5_8.r.l suffix7999 = some suffix8000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.r T2_1.l.l T3_2.r.r T4_10.l.r T5_8.r.l ([7673483973331594] ++ tail) = some tail from by
      intro tail
      rfl) suffix8000
  | decide +kernel

theorem ok_root_2_10_8_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.r T2_1.l.l T3_2.r.r T4_10.l.r T5_8.r.r suffix8000 = some suffix8001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.r T2_1.l.l T3_2.r.r T4_10.l.r T5_8.r.r ([6688124753538374] ++ tail) = some tail from by
      intro tail
      rfl) suffix8001
  | decide +kernel

theorem ok_root_2_10_8_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.r T2_1.l.r T3_2.r.l T4_10.l.l T5_8.r.l suffix8001 = some suffix8002 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.r T2_1.l.r T3_2.r.l T4_10.l.l T5_8.r.l ([8618127452887274] ++ tail) = some tail from by
      intro tail
      rfl) suffix8002
  | decide +kernel

theorem ok_root_2_10_8_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.r T2_1.l.r T3_2.r.l T4_10.l.l T5_8.r.r suffix8002 = some suffix8035 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.r T2_1.l.r T3_2.r.l T4_10.l.l T5_8.r.r ([0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 21, 21, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix8035
  | decide +kernel

theorem ok_root_2_10_8_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.r T2_1.l.r T3_2.r.l T4_10.l.r T5_8.r.l suffix8035 = some suffix8036 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.r T2_1.l.r T3_2.r.l T4_10.l.r T5_8.r.l ([738140484021119274] ++ tail) = some tail from by
      intro tail
      rfl) suffix8036
  | decide +kernel

theorem ok_root_2_10_8_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.r T2_1.l.r T3_2.r.l T4_10.l.r T5_8.r.r suffix8036 = some suffix8069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.r T2_1.l.r T3_2.r.l T4_10.l.r T5_8.r.r ([0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 18012053574359474, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix8069
  | decide +kernel

theorem ok_root_2_10_8_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.r T2_1.l.r T3_2.r.r T4_10.l.l T5_8.r.l suffix8069 = some suffix8070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.r T2_1.l.r T3_2.r.r T4_10.l.l T5_8.r.l ([8328105726236618] ++ tail) = some tail from by
      intro tail
      rfl) suffix8070
  | decide +kernel

theorem ok_root_2_10_8_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.r T2_1.l.r T3_2.r.r T4_10.l.l T5_8.r.r suffix8070 = some suffix8099 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.r T2_1.l.r T3_2.r.r T4_10.l.l T5_8.r.r ([0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix8099
  | decide +kernel

theorem ok_root_2_10_8_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.r T2_1.l.r T3_2.r.r T4_10.l.r T5_8.r.l suffix8099 = some suffix8100 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.r T2_1.l.r T3_2.r.r T4_10.l.r T5_8.r.l ([449875185490659346] ++ tail) = some tail from by
      intro tail
      rfl) suffix8100
  | decide +kernel

theorem ok_root_2_10_8_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.r T2_1.l.r T3_2.r.r T4_10.l.r T5_8.r.r suffix8100 = some suffix8133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.r T2_1.l.r T3_2.r.r T4_10.l.r T5_8.r.r ([0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix8133
  | decide +kernel

theorem ok_root_2_10_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.r.v).add T4_10.l.v).add T5_8.r.v) T1_8.r T2_1.l T3_2.r T4_10.l T5_8.r suffix7656 = some suffix8133 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_1.l T3_2.r T4_10.l T5_8.r suffix7657 = some suffix8133
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7993)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7825)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7752)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7718)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7685)
            · exact ok_root_2_10_8_b21_b0
            · exact ok_root_2_10_8_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7719)
            · exact ok_root_2_10_8_b21_b2
            · exact ok_root_2_10_8_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7793)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7764)
            · exact ok_root_2_10_8_b21_b4
            · exact ok_root_2_10_8_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7794)
            · exact ok_root_2_10_8_b21_b6
            · exact ok_root_2_10_8_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7925)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7891)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7858)
            · exact ok_root_2_10_8_b21_b8
            · exact ok_root_2_10_8_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7892)
            · exact ok_root_2_10_8_b21_b10
            · exact ok_root_2_10_8_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7959)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7926)
            · exact ok_root_2_10_8_b21_b12
            · exact ok_root_2_10_8_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7960)
            · exact ok_root_2_10_8_b21_b14
            · exact ok_root_2_10_8_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8001)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7997)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7995)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7994)
            · exact ok_root_2_10_8_b21_b16
            · exact ok_root_2_10_8_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7996)
            · exact ok_root_2_10_8_b21_b18
            · exact ok_root_2_10_8_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7999)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7998)
            · exact ok_root_2_10_8_b21_b20
            · exact ok_root_2_10_8_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8000)
            · exact ok_root_2_10_8_b21_b22
            · exact ok_root_2_10_8_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8069)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8035)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8002)
            · exact ok_root_2_10_8_b21_b24
            · exact ok_root_2_10_8_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8036)
            · exact ok_root_2_10_8_b21_b26
            · exact ok_root_2_10_8_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8099)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8070)
            · exact ok_root_2_10_8_b21_b28
            · exact ok_root_2_10_8_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8100)
            · exact ok_root_2_10_8_b21_b30
            · exact ok_root_2_10_8_b21_b31

theorem ok_root_2_10_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_8.l.v) T1_8.r T2_1.l T3_2.r T4_10.r T5_8.l suffix8133 = some suffix8134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_8.l.v) T1_8.r T2_1.l T3_2.r T4_10.r T5_8.l ([1417516310662220482] ++ tail) = some tail from by
      intro tail
      rfl) suffix8134
  | decide +kernel

theorem ok_root_2_10_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_8.r.v) T1_8.r T2_1.l T3_2.r T4_10.r T5_8.r suffix8134 = some suffix8180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_8.r.v) T1_8.r T2_1.l T3_2.r T4_10.r T5_8.r ([0, 1966502930828335698, 2289732798816197734, 1894225434607819114, 2217349912612568070, 2685821030739508082, 2471455663957407754, 2785955752903244354, 2992954201463593506, 2435339086422238930, 0, 551, 551, 3699051361657165818, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 3028745512703719786, 674484022106885106, 592350736118865918, 413112756516981594, 420800688685387582, 1632268988380388702, 1615894158505863474, 1498471066892536854, 2173729836668631930, 1489731968087238754, 1291050723753651050, 2146470976321190666] ++ tail) = some tail from by
      intro tail
      rfl) suffix8180
  | decide +kernel

theorem ok_root_2_10_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_8.l.v) T1_8.r T2_1.r T3_2.l T4_10.l T5_8.l suffix8180 = some suffix8181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_8.l.v) T1_8.r T2_1.r T3_2.l T4_10.l T5_8.l ([1877269594509527210] ++ tail) = some tail from by
      intro tail
      rfl) suffix8181
  | decide +kernel

theorem ok_root_2_10_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_8.r.v) T1_8.r T2_1.r T3_2.l T4_10.l T5_8.r suffix8181 = some suffix8260 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_8.r.v) T1_8.r T2_1.r T3_2.l T4_10.l T5_8.r ([0, 2112186283968276266, 2256300412083604406, 2841391810025920818, 1986085666267973042, 0, 2175236369950581850, 535, 551, 2337365506069609498, 551, 535, 551, 551, 17, 535, 17, 3093971320604255142, 551, 535, 551, 551, 17, 1661824999630343210, 1968070838421521738, 1914026857495182682, 551, 535, 551, 551, 17, 2256301051423089938, 551, 535, 551, 551, 2507984880501696178, 0, 3264748200977007634, 3746484179710751962, 4043282414431114538, 551, 551, 551, 551, 3548492500967760862, 551, 551, 551, 2481358686017152274, 2607459492763002386, 551, 551, 551, 551, 2787629763057919178, 551, 551, 551, 2679639356299576594, 3075561218075297306, 1256501049585068634, 1107883163456190410, 0, 522334471844788298, 1008803061666641882, 551, 551, 551, 551, 17, 17, 551, 551, 405188379680962698, 1778445188757596186, 1697538424491403698, 1841969250100553522, 2309992686362609578] ++ tail) = some tail from by
      intro tail
      rfl) suffix8260
  | decide +kernel

theorem ok_root_2_10_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_8.l.v) T1_8.r T2_1.r T3_2.l T4_10.r T5_8.l suffix8260 = some suffix8260 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_8.l.v) T1_8.r T2_1.r T3_2.l T4_10.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8260
  | decide +kernel

theorem ok_root_2_10_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_8.r.v) T1_8.r T2_1.r T3_2.l T4_10.r T5_8.r suffix8260 = some suffix8263 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_8.r.v) T1_8.r T2_1.r T3_2.l T4_10.r T5_8.r ([0, 3111036827600394410, 2264464907742800282] ++ tail) = some tail from by
      intro tail
      rfl) suffix8263
  | decide +kernel

theorem ok_root_2_10_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.r.v).add T4_10.l.v).add T5_8.l.v) T1_8.r T2_1.r T3_2.r T4_10.l T5_8.l suffix8263 = some suffix8264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.r.v).add T4_10.l.v).add T5_8.l.v) T1_8.r T2_1.r T3_2.r T4_10.l T5_8.l ([1625147528106862074] ++ tail) = some tail from by
      intro tail
      rfl) suffix8264
  | decide +kernel

theorem ok_root_2_10_8_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.l T5_8.r.l suffix8265 = some suffix8266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.l T5_8.r.l ([1841970718786085862] ++ tail) = some tail from by
      intro tail
      rfl) suffix8266
  | decide +kernel

theorem ok_root_2_10_8_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.l T5_8.r.r suffix8266 = some suffix8299 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.l T5_8.r.r ([0, 551, 535, 551, 551, 299, 299, 299, 299, 551, 535, 551, 535, 551, 299, 551, 299, 551, 535, 551, 551, 551, 535, 551, 551, 551, 535, 551, 551, 551, 535, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix8299
  | decide +kernel

theorem ok_root_2_10_8_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.r T5_8.r.l suffix8299 = some suffix8300 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.r T5_8.r.l ([2462975448600929602] ++ tail) = some tail from by
      intro tail
      rfl) suffix8300
  | decide +kernel

theorem ok_root_2_10_8_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.r T5_8.r.r suffix8300 = some suffix8333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.r T5_8.r.r ([0, 551, 551, 551, 551, 551, 299, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix8333
  | decide +kernel

theorem ok_root_2_10_8_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.l T5_8.r.l suffix8333 = some suffix8334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.l T5_8.r.l ([1679841407171264982] ++ tail) = some tail from by
      intro tail
      rfl) suffix8334
  | decide +kernel

theorem ok_root_2_10_8_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.l T5_8.r.r suffix8334 = some suffix8367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.l T5_8.r.r ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 551, 299, 551, 299, 299, 299, 299, 299, 551, 299, 551, 299, 551, 299, 551, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix8367
  | decide +kernel

theorem ok_root_2_10_8_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.r T5_8.r.l suffix8367 = some suffix8368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.r T5_8.r.l ([2399969257621422982] ++ tail) = some tail from by
      intro tail
      rfl) suffix8368
  | decide +kernel

theorem ok_root_2_10_8_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.r T5_8.r.r suffix8368 = some suffix8401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.r T5_8.r.r ([0, 299, 299, 551, 299, 299, 299, 551, 299, 551, 299, 551, 551, 299, 299, 551, 299, 551, 299, 551, 551, 551, 299, 551, 299, 551, 551, 551, 551, 551, 299, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix8401
  | decide +kernel

theorem ok_root_2_10_8_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.l T5_8.r.l suffix8401 = some suffix8402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.l T5_8.r.l ([2472474494743806574] ++ tail) = some tail from by
      intro tail
      rfl) suffix8402
  | decide +kernel

theorem ok_root_2_10_8_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.l T5_8.r.r suffix8402 = some suffix8403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.l T5_8.r.r ([2580560413681312550] ++ tail) = some tail from by
      intro tail
      rfl) suffix8403
  | decide +kernel

theorem ok_root_2_10_8_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.r T5_8.r.l suffix8403 = some suffix8403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.r T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8403
  | decide +kernel

theorem ok_root_2_10_8_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.r T5_8.r.r suffix8403 = some suffix8404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.r T5_8.r.r ([3084603807860761706] ++ tail) = some tail from by
      intro tail
      rfl) suffix8404
  | decide +kernel

theorem ok_root_2_10_8_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.l T5_8.r.l suffix8404 = some suffix8405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.l T5_8.r.l ([2400417115588706438] ++ tail) = some tail from by
      intro tail
      rfl) suffix8405
  | decide +kernel

theorem ok_root_2_10_8_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.l T5_8.r.r suffix8405 = some suffix8406 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.l T5_8.r.r ([2472474323373113550] ++ tail) = some tail from by
      intro tail
      rfl) suffix8406
  | decide +kernel

theorem ok_root_2_10_8_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.r T5_8.r.l suffix8406 = some suffix8407 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.r T5_8.r.l ([2814370474256269902] ++ tail) = some tail from by
      intro tail
      rfl) suffix8407
  | decide +kernel

theorem ok_root_2_10_8_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.r T5_8.r.r suffix8407 = some suffix8408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.r T5_8.r.r ([3084665642505183798] ++ tail) = some tail from by
      intro tail
      rfl) suffix8408
  | decide +kernel

theorem ok_root_2_10_8_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.l T5_8.r.l suffix8408 = some suffix8409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.l T5_8.r.l ([909725011830707834] ++ tail) = some tail from by
      intro tail
      rfl) suffix8409
  | decide +kernel

theorem ok_root_2_10_8_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.l T5_8.r.r suffix8409 = some suffix8440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.l T5_8.r.r ([0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix8440
  | decide +kernel

theorem ok_root_2_10_8_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.r T5_8.r.l suffix8440 = some suffix8441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.r T5_8.r.l ([1661378141344048914] ++ tail) = some tail from by
      intro tail
      rfl) suffix8441
  | decide +kernel

theorem ok_root_2_10_8_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.r T5_8.r.r suffix8441 = some suffix8472 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.r T5_8.r.r ([0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix8472
  | decide +kernel

theorem ok_root_2_10_8_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.l T5_8.r.l suffix8472 = some suffix8473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.l T5_8.r.l ([693552513243755762] ++ tail) = some tail from by
      intro tail
      rfl) suffix8473
  | decide +kernel

theorem ok_root_2_10_8_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.l T5_8.r.r suffix8473 = some suffix8506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.l T5_8.r.r ([0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix8506
  | decide +kernel

theorem ok_root_2_10_8_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.r T5_8.r.l suffix8506 = some suffix8507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.r T5_8.r.l ([1526296746960668114] ++ tail) = some tail from by
      intro tail
      rfl) suffix8507
  | decide +kernel

theorem ok_root_2_10_8_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.r T5_8.r.r suffix8507 = some suffix8540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.r T5_8.r.r ([0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix8540
  | decide +kernel

theorem ok_root_2_10_8_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.l T5_8.r.l suffix8540 = some suffix8540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.l T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8540
  | decide +kernel

theorem ok_root_2_10_8_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.l T5_8.r.r suffix8540 = some suffix8541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.l T5_8.r.r ([1679839886912476610] ++ tail) = some tail from by
      intro tail
      rfl) suffix8541
  | decide +kernel

theorem ok_root_2_10_8_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.r T5_8.r.l suffix8541 = some suffix8541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.r T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8541
  | decide +kernel

theorem ok_root_2_10_8_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.r T5_8.r.r suffix8541 = some suffix8542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.r T5_8.r.r ([2228954444557969010] ++ tail) = some tail from by
      intro tail
      rfl) suffix8542
  | decide +kernel

theorem ok_root_2_10_8_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.l T5_8.r.l suffix8542 = some suffix8542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.l T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8542
  | decide +kernel

theorem ok_root_2_10_8_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.l T5_8.r.r suffix8542 = some suffix8543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.l T5_8.r.r ([1508703410377413638] ++ tail) = some tail from by
      intro tail
      rfl) suffix8543
  | decide +kernel

theorem ok_root_2_10_8_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.r T5_8.r.l suffix8543 = some suffix8543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.r T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8543
  | decide +kernel

theorem ok_root_2_10_8_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.r T5_8.r.r suffix8543 = some suffix8544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.r T5_8.r.r ([2138917868311119074] ++ tail) = some tail from by
      intro tail
      rfl) suffix8544
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_01
