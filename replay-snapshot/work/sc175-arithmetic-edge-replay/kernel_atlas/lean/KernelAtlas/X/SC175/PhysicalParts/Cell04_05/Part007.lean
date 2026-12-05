import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_05.Part006

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_6_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.r.v).add T4_6.r.v).add T5_0.l.v) T1_4.r T2_5.l T3_2.r T4_6.r T5_0.l suffix7342 = some suffix7343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.r.v).add T4_6.r.v).add T5_0.l.v) T1_4.r T2_5.l T3_2.r T4_6.r T5_0.l ([1579251729998532614] ++ tail) = some tail from by
      intro tail
      rfl) suffix7343
  | decide +kernel

theorem ok_root_2_6_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.r.v).add T4_6.r.v).add T5_0.r.v) T1_4.r T2_5.l T3_2.r T4_6.r T5_0.r suffix7343 = some suffix7366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.r.v).add T4_6.r.v).add T5_0.r.v) T1_4.r T2_5.l T3_2.r T4_6.r T5_0.r ([0, 439542515100545878, 7689831781799522, 736621709183939454, 61776955975923290, 7540693136152050, 817273645016543358, 61223309785690958, 7180337444475774, 1078227319467798734, 358284954557215646, 115170065799705470, 1669613156315402246, 891374564389417838, 2011737039652778070, 1319137243582952390, 791777429201875798, 2137205760431828998, 1381392516413935622, 827309746036912134, 2335188119088164870, 1669508379979993094, 1070398581170499662] ++ tail) = some tail from by
      intro tail
      rfl) suffix7366
  | decide +kernel

theorem ok_root_2_6_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.l.v).add T4_6.l.v).add T5_0.l.v) T1_4.r T2_5.r T3_2.l T4_6.l T5_0.l suffix7366 = some suffix7367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.l.v).add T4_6.l.v).add T5_0.l.v) T1_4.r T2_5.r T3_2.l T4_6.l T5_0.l ([2488328459465375750] ++ tail) = some tail from by
      intro tail
      rfl) suffix7367
  | decide +kernel

theorem ok_root_2_6_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.l.v).add T4_6.l.v).add T5_0.r.v) T1_4.r T2_5.r T3_2.l T4_6.l T5_0.r suffix7367 = some suffix7459 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.l.v).add T4_6.l.v).add T5_0.r.v) T1_4.r T2_5.r T3_2.l T4_6.l T5_0.r ([0, 2460735236601364558, 0, 1451, 1451, 1451, 1451, 1451, 1451, 817467468669071366, 2703586482952159470, 0, 1451, 63, 1451, 63, 555, 63, 63, 63, 1451, 63, 1451, 63, 1451, 63, 63, 63, 1451, 1451, 1451, 63, 1451, 63, 555, 63, 1451, 63, 1451, 63, 1451, 63, 1875206201582727174, 0, 1261974215766536198, 63, 63, 63, 63, 555, 63, 63, 63, 63, 63, 2325108836503740422, 63, 555, 63, 555, 63, 63, 2586023109000388614, 63, 63, 2811400933859131686, 1884011683361153030, 3520038922444300622, 3636446494810243246, 0, 1451, 1451, 1451, 1451, 1451, 555, 1451, 1451, 1451, 63, 1451, 2812394050062794758, 0, 3343123923828203614, 63, 2667575647260065798, 555, 63, 63, 4357092597774573910, 3762310532893704406, 2839257876456046598] ++ tail) = some tail from by
      intro tail
      rfl) suffix7459
  | decide +kernel

theorem ok_root_2_6_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.l.v).add T4_6.r.v).add T5_0.l.v) T1_4.r T2_5.r T3_2.l T4_6.r T5_0.l suffix7459 = some suffix7459 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.l.v).add T4_6.r.v).add T5_0.l.v) T1_4.r T2_5.r T3_2.l T4_6.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7459
  | decide +kernel

theorem ok_root_2_6_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.l.v).add T4_6.r.v).add T5_0.r.v) T1_4.r T2_5.r T3_2.l T4_6.r T5_0.r suffix7459 = some suffix7462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.l.v).add T4_6.r.v).add T5_0.r.v) T1_4.r T2_5.r T3_2.l T4_6.r T5_0.r ([0, 376044713947279366, 1858036038538153990] ++ tail) = some tail from by
      intro tail
      rfl) suffix7462
  | decide +kernel

theorem ok_root_2_6_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.r.v).add T4_6.l.v).add T5_0.l.v) T1_4.r T2_5.r T3_2.r T4_6.l T5_0.l suffix7462 = some suffix7463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.r.v).add T4_6.l.v).add T5_0.l.v) T1_4.r T2_5.r T3_2.r T4_6.l T5_0.l ([2956016493695971334] ++ tail) = some tail from by
      intro tail
      rfl) suffix7463
  | decide +kernel

theorem ok_root_2_6_0_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.l.l T5_0.r.l suffix7464 = some suffix7465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.l.l T5_0.r.l ([2901379742796775830] ++ tail) = some tail from by
      intro tail
      rfl) suffix7465
  | decide +kernel

theorem ok_root_2_6_0_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.l.l T5_0.r.r suffix7465 = some suffix7498 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.l.l T5_0.r.r ([0, 555, 63, 63, 63, 555, 63, 555, 63, 1451, 63, 63, 63, 3225120461874750006, 63, 555, 63, 555, 63, 555, 63, 555, 351, 555, 63, 1451, 63, 1451, 63, 3770416115434185374, 63, 3279401048835645782, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix7498
  | decide +kernel

theorem ok_root_2_6_0_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.l.r T5_0.r.l suffix7498 = some suffix7499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.l.r T5_0.r.l ([2072995115021119494] ++ tail) = some tail from by
      intro tail
      rfl) suffix7499
  | decide +kernel

theorem ok_root_2_6_0_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.l.r T5_0.r.r suffix7499 = some suffix7532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.l.r T5_0.r.r ([0, 63, 63, 555, 63, 555, 63, 555, 63, 63, 63, 63, 63, 63, 63, 555, 63, 555, 63, 555, 63, 555, 63, 555, 63, 63, 63, 2099590669234409478, 63, 555, 63, 555, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix7532
  | decide +kernel

theorem ok_root_2_6_0_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.l.l T5_0.r.l suffix7532 = some suffix7533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.l.l T5_0.r.l ([3081145401402475062] ++ tail) = some tail from by
      intro tail
      rfl) suffix7533
  | decide +kernel

theorem ok_root_2_6_0_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.l.l T5_0.r.r suffix7533 = some suffix7566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.l.l T5_0.r.r ([0, 555, 351, 555, 63, 695, 351, 555, 351, 3252036489342878318, 351, 2675426701674807582, 63, 695, 351, 695, 555, 555, 351, 555, 351, 695, 351, 555, 555, 3770319341231137486, 351, 3297309868459090318, 63, 695, 351, 695, 555] ++ tail) = some tail from by
      intro tail
      rfl) suffix7566
  | decide +kernel

theorem ok_root_2_6_0_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.l.r T5_0.r.l suffix7566 = some suffix7567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.l.r T5_0.r.l ([2270726836700205062] ++ tail) = some tail from by
      intro tail
      rfl) suffix7567
  | decide +kernel

theorem ok_root_2_6_0_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.l.r T5_0.r.r suffix7567 = some suffix7600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.l.r T5_0.r.r ([0, 555, 63, 555, 63, 555, 555, 555, 555, 555, 63, 555, 63, 695, 555, 1468357311435771910, 555, 555, 63, 555, 63, 555, 555, 555, 555, 555, 63, 555, 63, 2792678449862197390, 555, 2225251697258844166, 555] ++ tail) = some tail from by
      intro tail
      rfl) suffix7600
  | decide +kernel

theorem ok_root_2_6_0_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.l.l T5_0.r.l suffix7600 = some suffix7601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.l.l T5_0.r.l ([3081093372168372414] ++ tail) = some tail from by
      intro tail
      rfl) suffix7601
  | decide +kernel

theorem ok_root_2_6_0_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.l.l T5_0.r.r suffix7601 = some suffix7602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.l.l T5_0.r.r ([3009141417145655758] ++ tail) = some tail from by
      intro tail
      rfl) suffix7602
  | decide +kernel

theorem ok_root_2_6_0_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.l.r T5_0.r.l suffix7602 = some suffix7602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.l.r T5_0.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7602
  | decide +kernel

theorem ok_root_2_6_0_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.l.r T5_0.r.r suffix7602 = some suffix7603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.l.r T5_0.r.r ([2072745070572789766] ++ tail) = some tail from by
      intro tail
      rfl) suffix7603
  | decide +kernel

theorem ok_root_2_6_0_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.l.l T5_0.r.l suffix7603 = some suffix7604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.l.l T5_0.r.l ([3197817466443637110] ++ tail) = some tail from by
      intro tail
      rfl) suffix7604
  | decide +kernel

theorem ok_root_2_6_0_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.l.l T5_0.r.r suffix7604 = some suffix7605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.l.l T5_0.r.r ([3179829516342444670] ++ tail) = some tail from by
      intro tail
      rfl) suffix7605
  | decide +kernel

theorem ok_root_2_6_0_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.l.r T5_0.r.l suffix7605 = some suffix7606 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.l.r T5_0.r.l ([2576699379061665798] ++ tail) = some tail from by
      intro tail
      rfl) suffix7606
  | decide +kernel

theorem ok_root_2_6_0_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.l.r T5_0.r.r suffix7606 = some suffix7607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.l.r T5_0.r.r ([2270393289497735174] ++ tail) = some tail from by
      intro tail
      rfl) suffix7607
  | decide +kernel

theorem ok_root_2_6_0_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.l.l T5_0.r.l suffix7607 = some suffix7608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.l.l T5_0.r.l ([3762248105544819014] ++ tail) = some tail from by
      intro tail
      rfl) suffix7608
  | decide +kernel

theorem ok_root_2_6_0_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.l.l T5_0.r.r suffix7608 = some suffix7639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.l.l T5_0.r.r ([0, 1451, 555, 555, 63, 4500627166401422246, 555, 555, 555, 1451, 1451, 1451, 63, 4230112649877603070, 1451, 3815671919544230342, 63, 4609153190033630314, 1451, 4536928625124237958, 1451, 4609082778348233874, 4609425722535892514, 4536840621244400310, 555, 1451, 1451, 9, 4609030233676199122, 4266334896518619686, 4590813671366746838] ++ tail) = some tail from by
      intro tail
      rfl) suffix7639
  | decide +kernel

theorem ok_root_2_6_0_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.l.r T5_0.r.l suffix7639 = some suffix7640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.l.r T5_0.r.l ([2992291641557737478] ++ tail) = some tail from by
      intro tail
      rfl) suffix7640
  | decide +kernel

theorem ok_root_2_6_0_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.l.r T5_0.r.r suffix7640 = some suffix7671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.l.r T5_0.r.r ([0, 555, 63, 555, 63, 555, 63, 555, 63, 3333778392819720270, 63, 1, 63, 3369710407045660814, 63, 2838294824907096070, 63, 4059424357407809822, 555, 1, 555, 4086357951292170590, 555, 3599864063622127630, 555, 4077359827303129366, 3451280795197669382, 3887927339775860974, 4104293412597563734, 1, 555] ++ tail) = some tail from by
      intro tail
      rfl) suffix7671
  | decide +kernel

theorem ok_root_2_6_0_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.l.l T5_0.r.l suffix7671 = some suffix7672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.l.l T5_0.r.l ([3870035309180027342] ++ tail) = some tail from by
      intro tail
      rfl) suffix7672
  | decide +kernel

theorem ok_root_2_6_0_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.l.l T5_0.r.r suffix7672 = some suffix7705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.l.l T5_0.r.r ([0, 4482515985098974166, 351, 555, 555, 4473412003051275262, 4608933141620557210, 4022902961999839910, 555, 4212001477165081390, 4536462655532188670, 3824582344595907062, 555, 4193903498592101206, 4518342678136742938, 3815478371138109990, 1375, 4608994774493578410, 4609355310850504242, 4536752625954505446, 555, 4608915558133621954, 4609284890583586378, 4518650232155144982, 1375, 4581604093253100422, 4608942229813155050, 4257239719153853014, 4581709680729105158, 4554494508788941742, 4608854225958511866, 4239137333944410758, 4563598499426665262] ++ tail) = some tail from by
      intro tail
      rfl) suffix7705
  | decide +kernel

theorem ok_root_2_6_0_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.l.r T5_0.r.l suffix7705 = some suffix7706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.l.r T5_0.r.l ([3172154022936002566] ++ tail) = some tail from by
      intro tail
      rfl) suffix7706
  | decide +kernel

theorem ok_root_2_6_0_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.l.r T5_0.r.r suffix7706 = some suffix7739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.l.r T5_0.r.r ([0, 555, 555, 555, 555, 555, 555, 555, 555, 3387628031352062150, 63, 2883198871254294534, 63, 3396538456403730686, 555, 2919086922253737990, 555, 4104284354511741334, 555, 3626788870003400782, 555, 4104196359221838278, 555, 3635708082558156926, 555, 3887839353075876134, 555, 3500450981062459398, 555, 3887751374965834078, 1375, 3509365804160630846, 555] ++ tail) = some tail from by
      intro tail
      rfl) suffix7739
  | decide +kernel

theorem ok_root_2_6_0_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.l.l T5_0.r.l suffix7739 = some suffix7739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.l.l T5_0.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7739
  | decide +kernel

theorem ok_root_2_6_0_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.l.l T5_0.r.r suffix7739 = some suffix7740 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.l.l T5_0.r.r ([3888076959256224118] ++ tail) = some tail from by
      intro tail
      rfl) suffix7740
  | decide +kernel

theorem ok_root_2_6_0_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.l.r T5_0.r.l suffix7740 = some suffix7740 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.l.r T5_0.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7740
  | decide +kernel

theorem ok_root_2_6_0_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.l.r T5_0.r.r suffix7740 = some suffix7741 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.l.r T5_0.r.r ([3019120326536962054] ++ tail) = some tail from by
      intro tail
      rfl) suffix7741
  | decide +kernel

theorem ok_root_2_6_0_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.l.l T5_0.r.l suffix7741 = some suffix7741 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.l.l T5_0.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7741
  | decide +kernel

theorem ok_root_2_6_0_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.l.l T5_0.r.r suffix7741 = some suffix7742 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.l.l T5_0.r.r ([3977783802274284038] ++ tail) = some tail from by
      intro tail
      rfl) suffix7742
  | decide +kernel

theorem ok_root_2_6_0_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.l.r T5_0.r.l suffix7742 = some suffix7742 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.l.r T5_0.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7742
  | decide +kernel

theorem ok_root_2_6_0_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.l.r T5_0.r.r suffix7742 = some suffix7743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.l.r T5_0.r.r ([3198912382112350214] ++ tail) = some tail from by
      intro tail
      rfl) suffix7743
  | decide +kernel

theorem ok_root_2_6_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.r.v).add T4_6.l.v).add T5_0.r.v) T1_4.r T2_5.r T3_2.r T4_6.l T5_0.r suffix7463 = some suffix7743 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_5.r T3_2.r T4_6.l T5_0.r suffix7464 = some suffix7743
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7607)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7600)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7532)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7498)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7465)
            · exact ok_root_2_6_0_b29_b0
            · exact ok_root_2_6_0_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7499)
            · exact ok_root_2_6_0_b29_b2
            · exact ok_root_2_6_0_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7566)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7533)
            · exact ok_root_2_6_0_b29_b4
            · exact ok_root_2_6_0_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7567)
            · exact ok_root_2_6_0_b29_b6
            · exact ok_root_2_6_0_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7603)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7602)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7601)
            · exact ok_root_2_6_0_b29_b8
            · exact ok_root_2_6_0_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7602)
            · exact ok_root_2_6_0_b29_b10
            · exact ok_root_2_6_0_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7605)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7604)
            · exact ok_root_2_6_0_b29_b12
            · exact ok_root_2_6_0_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7606)
            · exact ok_root_2_6_0_b29_b14
            · exact ok_root_2_6_0_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7739)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7671)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7639)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7608)
            · exact ok_root_2_6_0_b29_b16
            · exact ok_root_2_6_0_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7640)
            · exact ok_root_2_6_0_b29_b18
            · exact ok_root_2_6_0_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7705)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7672)
            · exact ok_root_2_6_0_b29_b20
            · exact ok_root_2_6_0_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7706)
            · exact ok_root_2_6_0_b29_b22
            · exact ok_root_2_6_0_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7741)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7740)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7739)
            · exact ok_root_2_6_0_b29_b24
            · exact ok_root_2_6_0_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7740)
            · exact ok_root_2_6_0_b29_b26
            · exact ok_root_2_6_0_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7742)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7741)
            · exact ok_root_2_6_0_b29_b28
            · exact ok_root_2_6_0_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7742)
            · exact ok_root_2_6_0_b29_b30
            · exact ok_root_2_6_0_b29_b31

theorem ok_root_2_6_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.r.v).add T4_6.r.v).add T5_0.l.v) T1_4.r T2_5.r T3_2.r T4_6.r T5_0.l suffix7743 = some suffix7743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.r.v).add T4_6.r.v).add T5_0.l.v) T1_4.r T2_5.r T3_2.r T4_6.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7743
  | decide +kernel

theorem ok_root_2_6_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.r.v).add T4_6.r.v).add T5_0.r.v) T1_4.r T2_5.r T3_2.r T4_6.r T5_0.r suffix7743 = some suffix7760 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.r.v).add T4_6.r.v).add T5_0.r.v) T1_4.r T2_5.r T3_2.r T4_6.r T5_0.r ([0, 1514900973879291910, 528885694962020358, 303960903047442582, 1658708315938041862, 771772228671893606, 483893850511765734, 1451701535048544262, 1577450541074010118, 1, 2029014460310597638, 1, 2541896957944705030, 2024756820344999942, 1686688472526934022, 1, 2487695913694134278] ++ tail) = some tail from by
      intro tail
      rfl) suffix7760
  | decide +kernel

theorem ok_root_2_6_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_5.v).add T3_2.v).add T4_6.v).add T5_0.v) T1_4 T2_5 T3_2 T4_6 T5_0 suffix5995 = some suffix7760 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_5 T3_2 T4_6 T5_0 suffix5996 = some suffix7760
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6786)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6577)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6210)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6208)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6005)
            · exact ok_root_2_6_0_b0
            · exact ok_root_2_6_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6209)
            · exact ok_root_2_6_0_b2
            · exact ok_root_2_6_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6570)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6215)
            · exact ok_root_2_6_0_b4
            · exact ok_root_2_6_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6570)
            · exact ok_root_2_6_0_b6
            · exact ok_root_2_6_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6638)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6637)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6578)
            · exact ok_root_2_6_0_b8
            · exact ok_root_2_6_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6637)
            · exact ok_root_2_6_0_b10
            · exact ok_root_2_6_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6783)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6639)
            · exact ok_root_2_6_0_b12
            · exact ok_root_2_6_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6783)
            · exact ok_root_2_6_0_b14
            · exact ok_root_2_6_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7366)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6966)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6958)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6787)
            · exact ok_root_2_6_0_b16
            · exact ok_root_2_6_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6959)
            · exact ok_root_2_6_0_b18
            · exact ok_root_2_6_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6967)
            · exact ok_root_2_6_0_b20
            · exact ok_root_2_6_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7343)
            · exact ok_root_2_6_0_b22
            · exact ok_root_2_6_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7462)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7459)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7367)
            · exact ok_root_2_6_0_b24
            · exact ok_root_2_6_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7459)
            · exact ok_root_2_6_0_b26
            · exact ok_root_2_6_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7743)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7463)
            · exact ok_root_2_6_0_b28
            · exact ok_root_2_6_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7743)
            · exact ok_root_2_6_0_b30
            · exact ok_root_2_6_0_b31

theorem ok_root_2_6_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.l.v).add T5_1.l.v) T1_4.l T2_5.l T3_2.l T4_6.l T5_1.l suffix7761 = some suffix7872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.l.v).add T5_1.l.v) T1_4.l T2_5.l T3_2.l T4_6.l T5_1.l ([0, 21, 21, 0, 555, 21, 21, 555, 351, 351, 555, 21, 21, 351, 351, 63, 555, 21, 21, 21, 0, 555, 555, 555, 351, 351, 555, 555, 555, 555, 555, 555, 351, 351, 555, 555, 8345525592469046, 21, 0, 555, 21, 21, 555, 555, 8481644911577126, 21, 63, 21, 21, 0, 555, 555, 555, 351, 351, 63, 555, 63, 63, 63, 63, 63, 63, 63, 63, 555, 555, 63, 555, 63, 351, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 0, 351, 555, 21, 351, 351, 63, 351, 555, 206644775131262694, 63, 63, 351, 63, 21, 0, 555, 63, 63, 555, 63, 63, 555, 63, 63, 63, 63, 63, 63, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix7872
  | decide +kernel

theorem ok_root_2_6_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.l.v).add T5_1.r.v) T1_4.l T2_5.l T3_2.l T4_6.l T5_1.r suffix7872 = some suffix7873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.l.v).add T5_1.r.v) T1_4.l T2_5.l T3_2.l T4_6.l T5_1.r ([8886799796673758] ++ tail) = some tail from by
      intro tail
      rfl) suffix7873
  | decide +kernel

theorem ok_root_2_6_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.r.v).add T5_1.l.v) T1_4.l T2_5.l T3_2.l T4_6.r T5_1.l suffix7873 = some suffix7875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.r.v).add T5_1.l.v) T1_4.l T2_5.l T3_2.l T4_6.r T5_1.l ([0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix7875
  | decide +kernel

theorem ok_root_2_6_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.r.v).add T5_1.r.v) T1_4.l T2_5.l T3_2.l T4_6.r T5_1.r suffix7875 = some suffix7875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.r.v).add T5_1.r.v) T1_4.l T2_5.l T3_2.l T4_6.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7875
  | decide +kernel

theorem ok_root_2_6_1_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_6.l.l T5_1.l.l suffix7876 = some suffix7877 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_6.l.l T5_1.l.l ([7338786017938338] ++ tail) = some tail from by
      intro tail
      rfl) suffix7877
  | decide +kernel

theorem ok_root_2_6_1_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_6.l.l T5_1.l.r suffix7877 = some suffix7878 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_6.l.l T5_1.l.r ([7796276635315494] ++ tail) = some tail from by
      intro tail
      rfl) suffix7878
  | decide +kernel

theorem ok_root_2_6_1_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_6.l.r T5_1.l.l suffix7878 = some suffix7879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_6.l.r T5_1.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix7879
  | decide +kernel

theorem ok_root_2_6_1_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_6.l.r T5_1.l.r suffix7879 = some suffix7879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_6.l.r T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7879
  | decide +kernel

theorem ok_root_2_6_1_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_6.l.l T5_1.l.l suffix7879 = some suffix7880 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_6.l.l T5_1.l.l ([7382766067956846] ++ tail) = some tail from by
      intro tail
      rfl) suffix7880
  | decide +kernel

theorem ok_root_2_6_1_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_6.l.l T5_1.l.r suffix7880 = some suffix7881 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_6.l.l T5_1.l.r ([224070170416238006] ++ tail) = some tail from by
      intro tail
      rfl) suffix7881
  | decide +kernel

theorem ok_root_2_6_1_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_6.l.r T5_1.l.l suffix7881 = some suffix7882 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_6.l.r T5_1.l.l ([7242252299647602] ++ tail) = some tail from by
      intro tail
      rfl) suffix7882
  | decide +kernel

theorem ok_root_2_6_1_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_6.l.r T5_1.l.r suffix7882 = some suffix7882 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_6.l.r T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7882
  | decide +kernel

theorem ok_root_2_6_1_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_6.l.l T5_1.l.l suffix7882 = some suffix7914 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_6.l.l T5_1.l.l ([0, 555, 21, 555, 555, 21, 555, 21, 21, 21, 21, 21, 6530452067440762, 351, 21, 21, 351, 351, 555, 555, 351, 351, 555, 555, 351, 351, 555, 555, 351, 351, 555, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix7914
  | decide +kernel

theorem ok_root_2_6_1_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_6.l.l T5_1.l.r suffix7914 = some suffix7915 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_6.l.l T5_1.l.r ([7251211462503502] ++ tail) = some tail from by
      intro tail
      rfl) suffix7915
  | decide +kernel

theorem ok_root_2_6_1_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_6.l.r T5_1.l.l suffix7915 = some suffix7916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_6.l.r T5_1.l.l ([6828999757068594] ++ tail) = some tail from by
      intro tail
      rfl) suffix7916
  | decide +kernel

theorem ok_root_2_6_1_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_6.l.r T5_1.l.r suffix7916 = some suffix7917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_6.l.r T5_1.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix7917
  | decide +kernel

theorem ok_root_2_6_1_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_6.l.l T5_1.l.l suffix7917 = some suffix7943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_6.l.l T5_1.l.l ([0, 7005260177619402, 7515278408682282, 21, 6460134829357194, 7049274901756434, 6548078604900370, 6987736778185034, 6372233995163794, 7058105237101130, 351, 351, 555, 555, 7181035723971258, 351, 555, 7524091664857834, 351, 351, 555, 351, 351, 351, 6521673078913090, 7093246743460306] ++ tail) = some tail from by
      intro tail
      rfl) suffix7943
  | decide +kernel

theorem ok_root_2_6_1_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_6.l.l T5_1.l.r suffix7943 = some suffix7944 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_6.l.l T5_1.l.r ([7268884732956014] ++ tail) = some tail from by
      intro tail
      rfl) suffix7944
  | decide +kernel

theorem ok_root_2_6_1_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_6.l.r T5_1.l.l suffix7944 = some suffix7945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_6.l.r T5_1.l.l ([6741145983031682] ++ tail) = some tail from by
      intro tail
      rfl) suffix7945
  | decide +kernel

theorem ok_root_2_6_1_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_6.l.r T5_1.l.r suffix7945 = some suffix7946 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_6.l.r T5_1.l.r ([7207346877983490] ++ tail) = some tail from by
      intro tail
      rfl) suffix7946
  | decide +kernel

theorem ok_root_2_6_1_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.l T3_2.r.l T4_6.l.l T5_1.l.l suffix7946 = some suffix7973 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.l T3_2.r.l T4_6.l.l T5_1.l.l ([0, 555, 555, 555, 555, 351, 351, 555, 555, 351, 351, 555, 555, 555, 555, 555, 351, 555, 555, 351, 351, 555, 555, 351, 351, 555, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix7973
  | decide +kernel

theorem ok_root_2_6_1_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.l T3_2.r.l T4_6.l.l T5_1.l.r suffix7973 = some suffix7974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.l T3_2.r.l T4_6.l.l T5_1.l.r ([341699755466231470] ++ tail) = some tail from by
      intro tail
      rfl) suffix7974
  | decide +kernel

theorem ok_root_2_6_1_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.l T3_2.r.l T4_6.l.r T5_1.l.l suffix7974 = some suffix7975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.l T3_2.r.l T4_6.l.r T5_1.l.l ([7637629859388026] ++ tail) = some tail from by
      intro tail
      rfl) suffix7975
  | decide +kernel

theorem ok_root_2_6_1_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.l T3_2.r.l T4_6.l.r T5_1.l.r suffix7975 = some suffix7976 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.l T3_2.r.l T4_6.l.r T5_1.l.r ([8002813031230518] ++ tail) = some tail from by
      intro tail
      rfl) suffix7976
  | decide +kernel

theorem ok_root_2_6_1_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.l T3_2.r.r T4_6.l.l T5_1.l.l suffix7976 = some suffix8001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.l T3_2.r.r T4_6.l.l T5_1.l.l ([0, 555, 555, 351, 351, 555, 555, 555, 351, 555, 555, 555, 555, 555, 555, 555, 555, 351, 351, 555, 351, 351, 351, 555, 555] ++ tail) = some tail from by
      intro tail
      rfl) suffix8001
  | decide +kernel

theorem ok_root_2_6_1_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.l T3_2.r.r T4_6.l.l T5_1.l.r suffix8001 = some suffix8002 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.l T3_2.r.r T4_6.l.l T5_1.l.r ([935972458700639718] ++ tail) = some tail from by
      intro tail
      rfl) suffix8002
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_05
