import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell09_00.Part008

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_6_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_11.r.v) T1_9.r T2_0.l T3_7.r T4_6.l T5_11.r suffix11290 = some suffix11293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_11.r.v) T1_9.r T2_0.l T3_7.r T4_6.l T5_11.r ([0, 4583476954640308834, 3889667525437299418] ++ tail) = some tail from by
      intro tail
      rfl) suffix11293
  | decide +kernel

theorem ok_root_7_6_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_11.l.v) T1_9.r T2_0.l T3_7.r T4_6.r T5_11.l suffix11293 = some suffix11325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_11.l.v) T1_9.r T2_0.l T3_7.r T4_6.r T5_11.l ([0, 3443257008543231014, 0, 575, 575, 575, 575, 435, 575, 575, 575, 575, 575, 575, 575, 3538786975870889430, 435, 435, 435, 435, 575, 575, 3371524869804567450, 2749720258005814382, 13, 2490002544409653246, 3021180881677422166, 2336572165494632222, 3047001813449559262, 13, 2534959281206161406, 2967023336847707686] ++ tail) = some tail from by
      intro tail
      rfl) suffix11325
  | decide +kernel

theorem ok_root_7_6_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_11.r.v) T1_9.r T2_0.l T3_7.r T4_6.r T5_11.r suffix11325 = some suffix11326 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_11.r.v) T1_9.r T2_0.l T3_7.r T4_6.r T5_11.r ([2813324806481562394] ++ tail) = some tail from by
      intro tail
      rfl) suffix11326
  | decide +kernel

theorem ok_root_7_6_11_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.l.l T4_6.l.l T5_11.l.l suffix11327 = some suffix11328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.l.l T4_6.l.l T5_11.l.l ([3625694838686916614] ++ tail) = some tail from by
      intro tail
      rfl) suffix11328
  | decide +kernel

theorem ok_root_7_6_11_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.l.l T4_6.l.l T5_11.l.r suffix11328 = some suffix11329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.l.l T4_6.l.l T5_11.l.r ([4175634752061095942] ++ tail) = some tail from by
      intro tail
      rfl) suffix11329
  | decide +kernel

theorem ok_root_7_6_11_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.l.l T4_6.l.r T5_11.l.l suffix11329 = some suffix11330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.l.l T4_6.l.r T5_11.l.l ([3395914028288647686] ++ tail) = some tail from by
      intro tail
      rfl) suffix11330
  | decide +kernel

theorem ok_root_7_6_11_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.l.l T4_6.l.r T5_11.l.r suffix11330 = some suffix11331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.l.l T4_6.l.r T5_11.l.r ([4004462180612375078] ++ tail) = some tail from by
      intro tail
      rfl) suffix11331
  | decide +kernel

theorem ok_root_7_6_11_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.l.r T4_6.l.l T5_11.l.l suffix11331 = some suffix11364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.l.r T4_6.l.l T5_11.l.l ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix11364
  | decide +kernel

theorem ok_root_7_6_11_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.l.r T4_6.l.l T5_11.l.r suffix11364 = some suffix11395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.l.r T4_6.l.l T5_11.l.r ([0, 435, 967, 435, 967, 435, 967, 435, 435, 435, 967, 435, 967, 435, 967, 435, 967, 435, 435, 435, 435, 435, 435, 435, 21, 435, 4392088390734545430, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix11395
  | decide +kernel

theorem ok_root_7_6_11_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.l.r T4_6.l.r T5_11.l.l suffix11395 = some suffix11428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.l.r T4_6.l.r T5_11.l.l ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix11428
  | decide +kernel

theorem ok_root_7_6_11_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.l.r T4_6.l.r T5_11.l.r suffix11428 = some suffix11459 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.l.r T4_6.l.r T5_11.l.r ([0, 435, 967, 575, 575, 435, 575, 435, 575, 435, 575, 575, 575, 435, 575, 435, 575, 435, 435, 435, 435, 435, 435, 435, 4347052226957140678, 435, 575, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix11459
  | decide +kernel

theorem ok_root_7_6_11_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.l.l T4_6.l.l T5_11.l.l suffix11459 = some suffix11460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.l.l T4_6.l.l T5_11.l.l ([2982093937405722630] ++ tail) = some tail from by
      intro tail
      rfl) suffix11460
  | decide +kernel

theorem ok_root_7_6_11_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.l.l T4_6.l.l T5_11.l.r suffix11460 = some suffix11461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.l.l T4_6.l.l T5_11.l.r ([3491404808754356230] ++ tail) = some tail from by
      intro tail
      rfl) suffix11461
  | decide +kernel

theorem ok_root_7_6_11_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.l.l T4_6.l.r T5_11.l.l suffix11461 = some suffix11462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.l.l T4_6.l.r T5_11.l.l ([2828408394466951174] ++ tail) = some tail from by
      intro tail
      rfl) suffix11462
  | decide +kernel

theorem ok_root_7_6_11_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.l.l T4_6.l.r T5_11.l.r suffix11462 = some suffix11463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.l.l T4_6.l.r T5_11.l.r ([3572064518423478278] ++ tail) = some tail from by
      intro tail
      rfl) suffix11463
  | decide +kernel

theorem ok_root_7_6_11_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.l.r T4_6.l.l T5_11.l.l suffix11463 = some suffix11495 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.l.r T4_6.l.l T5_11.l.l ([0, 435, 435, 435, 435, 435, 435, 435, 435, 2063122698823798790, 1, 1909824449879879686, 2585583776720224262, 1189530645223215110, 967, 435, 967, 435, 435, 435, 435, 435, 435, 435, 435, 2666718947229515782, 435, 2585478223629189126, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix11495
  | decide +kernel

theorem ok_root_7_6_11_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.l.r T4_6.l.l T5_11.l.r suffix11495 = some suffix11527 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.l.r T4_6.l.l T5_11.l.r ([0, 967, 967, 967, 967, 435, 967, 435, 967, 1, 1, 3189276734896103430, 1, 967, 967, 967, 967, 435, 4157822560670392430, 435, 4085738440914477342, 435, 967, 435, 435, 1, 3225208740574076934, 1, 3988115471587745798, 4176131765391155206, 435, 967] ++ tail) = some tail from by
      intro tail
      rfl) suffix11527
  | decide +kernel

theorem ok_root_7_6_11_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.l.r T4_6.l.r T5_11.l.l suffix11527 = some suffix11558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.l.r T4_6.l.r T5_11.l.l ([0, 435, 435, 575, 575, 435, 435, 435, 435, 1729478206319546374, 575, 575, 575, 575, 575, 575, 575, 435, 435, 435, 435, 435, 435, 435, 435, 2477180709327806470, 575, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix11558
  | decide +kernel

theorem ok_root_7_6_11_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.l.r T4_6.l.r T5_11.l.r suffix11558 = some suffix11591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.l.r T4_6.l.r T5_11.l.r ([0, 575, 4004717550777508246, 575, 575, 435, 575, 575, 575, 3135119104359759942, 3662338812528418982, 575, 575, 575, 575, 575, 575, 435, 4031686294674219470, 575, 575, 435, 435, 435, 575, 3153071878678519926, 3689307565015064798, 575, 3617232232762245518, 435, 4123402222048374818, 575, 575] ++ tail) = some tail from by
      intro tail
      rfl) suffix11591
  | decide +kernel

theorem ok_root_7_6_11_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.l.l T4_6.l.l T5_11.l.l suffix11591 = some suffix11592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.l.l T4_6.l.l T5_11.l.l ([3850584308518076462] ++ tail) = some tail from by
      intro tail
      rfl) suffix11592
  | decide +kernel

theorem ok_root_7_6_11_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.l.l T4_6.l.l T5_11.l.r suffix11592 = some suffix11592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.l.l T4_6.l.l T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11592
  | decide +kernel

theorem ok_root_7_6_11_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.l.l T4_6.l.r T5_11.l.l suffix11592 = some suffix11592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.l.l T4_6.l.r T5_11.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11592
  | decide +kernel

theorem ok_root_7_6_11_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.l.l T4_6.l.r T5_11.l.r suffix11592 = some suffix11592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.l.l T4_6.l.r T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11592
  | decide +kernel

theorem ok_root_7_6_11_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.l.r T4_6.l.l T5_11.l.l suffix11592 = some suffix11612 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.l.r T4_6.l.l T5_11.l.l ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix11612
  | decide +kernel

theorem ok_root_7_6_11_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.l.r T4_6.l.l T5_11.l.r suffix11612 = some suffix11623 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.l.r T4_6.l.l T5_11.l.r ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix11623
  | decide +kernel

theorem ok_root_7_6_11_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.l.r T4_6.l.r T5_11.l.l suffix11623 = some suffix11636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.l.r T4_6.l.r T5_11.l.l ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix11636
  | decide +kernel

theorem ok_root_7_6_11_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.l.r T4_6.l.r T5_11.l.r suffix11636 = some suffix11646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.l.r T4_6.l.r T5_11.l.r ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix11646
  | decide +kernel

theorem ok_root_7_6_11_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.l.l T4_6.l.l T5_11.l.l suffix11646 = some suffix11646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.l.l T4_6.l.l T5_11.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11646
  | decide +kernel

theorem ok_root_7_6_11_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.l.l T4_6.l.l T5_11.l.r suffix11646 = some suffix11646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.l.l T4_6.l.l T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11646
  | decide +kernel

theorem ok_root_7_6_11_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.l.l T4_6.l.r T5_11.l.l suffix11646 = some suffix11646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.l.l T4_6.l.r T5_11.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11646
  | decide +kernel

theorem ok_root_7_6_11_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.l.l T4_6.l.r T5_11.l.r suffix11646 = some suffix11646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.l.l T4_6.l.r T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11646
  | decide +kernel

theorem ok_root_7_6_11_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.l.r T4_6.l.l T5_11.l.l suffix11646 = some suffix11656 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.l.r T4_6.l.l T5_11.l.l ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix11656
  | decide +kernel

theorem ok_root_7_6_11_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.l.r T4_6.l.l T5_11.l.r suffix11656 = some suffix11667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.l.r T4_6.l.l T5_11.l.r ([0, 435, 435, 435, 435, 435, 435, 4338234817651802118, 435, 4546463938941808766, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix11667
  | decide +kernel

theorem ok_root_7_6_11_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.l.r T4_6.l.r T5_11.l.l suffix11667 = some suffix11676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.l.r T4_6.l.r T5_11.l.l ([0, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix11676
  | decide +kernel

theorem ok_root_7_6_11_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.l.r T4_6.l.r T5_11.l.r suffix11676 = some suffix11691 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.l.r T4_6.l.r T5_11.l.r ([0, 435, 435, 435, 435, 435, 435, 435, 435, 575, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix11691
  | decide +kernel

theorem ok_root_7_6_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_11.l.v) T1_9.r T2_0.r T3_7.l T4_6.l T5_11.l suffix11326 = some suffix11691 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.r T2_0.r T3_7.l T4_6.l T5_11.l suffix11327 = some suffix11691
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11591)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11459)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11331)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11329)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11328)
            · exact ok_root_7_6_11_b24_b0
            · exact ok_root_7_6_11_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11330)
            · exact ok_root_7_6_11_b24_b2
            · exact ok_root_7_6_11_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11395)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11364)
            · exact ok_root_7_6_11_b24_b4
            · exact ok_root_7_6_11_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11428)
            · exact ok_root_7_6_11_b24_b6
            · exact ok_root_7_6_11_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11463)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11461)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11460)
            · exact ok_root_7_6_11_b24_b8
            · exact ok_root_7_6_11_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11462)
            · exact ok_root_7_6_11_b24_b10
            · exact ok_root_7_6_11_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11527)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11495)
            · exact ok_root_7_6_11_b24_b12
            · exact ok_root_7_6_11_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11558)
            · exact ok_root_7_6_11_b24_b14
            · exact ok_root_7_6_11_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11646)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11592)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11592)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11592)
            · exact ok_root_7_6_11_b24_b16
            · exact ok_root_7_6_11_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11592)
            · exact ok_root_7_6_11_b24_b18
            · exact ok_root_7_6_11_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11623)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11612)
            · exact ok_root_7_6_11_b24_b20
            · exact ok_root_7_6_11_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11636)
            · exact ok_root_7_6_11_b24_b22
            · exact ok_root_7_6_11_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11646)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11646)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11646)
            · exact ok_root_7_6_11_b24_b24
            · exact ok_root_7_6_11_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11646)
            · exact ok_root_7_6_11_b24_b26
            · exact ok_root_7_6_11_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11667)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11656)
            · exact ok_root_7_6_11_b24_b28
            · exact ok_root_7_6_11_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11676)
            · exact ok_root_7_6_11_b24_b30
            · exact ok_root_7_6_11_b24_b31

theorem ok_root_7_6_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_11.r.v) T1_9.r T2_0.r T3_7.l T4_6.l T5_11.r suffix11691 = some suffix11700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_11.r.v) T1_9.r T2_0.r T3_7.l T4_6.l T5_11.r ([0, 4609311905626211270, 4483236679839589858, 4609198110593916974, 4609144299276018230, 4609302817228227770, 4240015911343089386, 4609215406087750014, 4609108805339415446] ++ tail) = some tail from by
      intro tail
      rfl) suffix11700
  | decide +kernel

theorem ok_root_7_6_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_11.l.v) T1_9.r T2_0.r T3_7.l T4_6.r T5_11.l suffix11700 = some suffix11821 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_11.l.v) T1_9.r T2_0.r T3_7.l T4_6.r T5_11.l ([0, 3134713530598269978, 3788350331199784034, 0, 575, 575, 575, 575, 435, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 435, 435, 575, 575, 575, 575, 435, 435, 575, 575, 0, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 435, 575, 435, 575, 575, 2513875015388240210, 13, 2486107953471574630, 3306360335214789230, 0, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 435, 435, 575, 575, 575, 575, 575, 0, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 1131086259712686034, 2640692686292469738, 3207015941471975570, 3564036162612160634, 0, 435, 0, 435, 575, 575, 575, 575, 575, 575, 2775774286515759290] ++ tail) = some tail from by
      intro tail
      rfl) suffix11821
  | decide +kernel

theorem ok_root_7_6_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_11.r.v) T1_9.r T2_0.r T3_7.l T4_6.r T5_11.r suffix11821 = some suffix11826 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_11.r.v) T1_9.r T2_0.r T3_7.l T4_6.r T5_11.r ([0, 13, 3789620764557272578, 13, 3690488795899356930] ++ tail) = some tail from by
      intro tail
      rfl) suffix11826
  | decide +kernel

theorem ok_root_7_6_11_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.l.l T5_11.l.l suffix11827 = some suffix11860 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.l.l T5_11.l.l ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix11860
  | decide +kernel

theorem ok_root_7_6_11_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.l.l T5_11.l.r suffix11860 = some suffix11893 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.l.l T5_11.l.r ([0, 435, 435, 435, 435, 435, 967, 435, 435, 435, 967, 435, 435, 435, 967, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix11893
  | decide +kernel

theorem ok_root_7_6_11_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.l.r T5_11.l.l suffix11893 = some suffix11926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.l.r T5_11.l.l ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix11926
  | decide +kernel

theorem ok_root_7_6_11_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.l.r T5_11.l.r suffix11926 = some suffix11959 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.l.r T5_11.l.r ([0, 435, 435, 435, 575, 435, 435, 435, 575, 435, 435, 435, 575, 435, 435, 435, 575, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix11959
  | decide +kernel

theorem ok_root_7_6_11_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.l.l T5_11.l.l suffix11959 = some suffix11992 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.l.l T5_11.l.l ([0, 435, 435, 435, 435, 435, 967, 435, 435, 435, 435, 435, 435, 879, 967, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix11992
  | decide +kernel

theorem ok_root_7_6_11_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.l.l T5_11.l.r suffix11992 = some suffix12025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.l.l T5_11.l.r ([0, 435, 967, 435, 967, 967, 967, 967, 967, 435, 967, 435, 967, 967, 967, 967, 967, 435, 435, 435, 435, 435, 967, 435, 967, 435, 435, 435, 435, 435, 967, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix12025
  | decide +kernel

theorem ok_root_7_6_11_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.l.r T5_11.l.l suffix12025 = some suffix12058 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.l.r T5_11.l.l ([0, 435, 435, 435, 435, 435, 435, 575, 575, 435, 435, 435, 435, 435, 435, 575, 575, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix12058
  | decide +kernel

theorem ok_root_7_6_11_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.l.r T5_11.l.r suffix12058 = some suffix12091 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.l.r T5_11.l.r ([0, 435, 575, 435, 575, 967, 967, 575, 575, 435, 575, 435, 575, 575, 967, 575, 575, 435, 435, 435, 435, 435, 435, 435, 575, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix12091
  | decide +kernel

theorem ok_root_7_6_11_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.l.l T5_11.l.l suffix12091 = some suffix12124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.l.l T5_11.l.l ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 967, 435, 435, 967, 967, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix12124
  | decide +kernel

theorem ok_root_7_6_11_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.l.l T5_11.l.r suffix12124 = some suffix12157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.l.l T5_11.l.r ([0, 435, 967, 435, 967, 435, 967, 435, 967, 967, 967, 967, 967, 967, 967, 967, 967, 435, 435, 435, 435, 435, 435, 435, 435, 435, 967, 435, 967, 435, 967, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix12157
  | decide +kernel

theorem ok_root_7_6_11_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.l.r T5_11.l.l suffix12157 = some suffix12190 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.l.r T5_11.l.l ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 575, 575, 435, 435, 575, 575, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix12190
  | decide +kernel

theorem ok_root_7_6_11_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.l.r T5_11.l.r suffix12190 = some suffix12223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.l.r T5_11.l.r ([0, 435, 575, 435, 575, 435, 575, 435, 575, 575, 575, 247, 247, 575, 575, 247, 247, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 575, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix12223
  | decide +kernel

theorem ok_root_7_6_11_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.l.l T5_11.l.l suffix12223 = some suffix12255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.l.l T5_11.l.l ([0, 435, 435, 435, 435, 967, 967, 967, 967, 967, 967, 967, 967, 9, 967, 967, 967, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 9, 9, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix12255
  | decide +kernel

theorem ok_root_7_6_11_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.l.l T5_11.l.r suffix12255 = some suffix12288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.l.l T5_11.l.r ([0, 967, 967, 435, 967, 967, 967, 967, 967, 967, 967, 967, 967, 967, 967, 967, 967, 435, 967, 435, 435, 967, 967, 435, 967, 967, 967, 435, 967, 967, 967, 967, 967] ++ tail) = some tail from by
      intro tail
      rfl) suffix12288
  | decide +kernel

theorem ok_root_7_6_11_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.l.r T5_11.l.l suffix12288 = some suffix12321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.l.r T5_11.l.l ([0, 435, 435, 435, 435, 967, 575, 575, 575, 575, 575, 575, 575, 1079982394307882230, 967, 575, 575, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 575, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix12321
  | decide +kernel

theorem ok_root_7_6_11_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.l.r T5_11.l.r suffix12321 = some suffix12354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.l.r T5_11.l.r ([0, 435, 575, 435, 575, 575, 575, 575, 575, 575, 575, 247, 247, 575, 967, 575, 575, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 967, 435, 575] ++ tail) = some tail from by
      intro tail
      rfl) suffix12354
  | decide +kernel

theorem ok_root_7_6_11_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.l.l T5_11.l.l suffix12354 = some suffix12387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.l.l T5_11.l.l ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix12387
  | decide +kernel

theorem ok_root_7_6_11_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.l.l T5_11.l.r suffix12387 = some suffix12417 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.l.l T5_11.l.r ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix12417
  | decide +kernel

theorem ok_root_7_6_11_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.l.r T5_11.l.l suffix12417 = some suffix12449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.l.r T5_11.l.l ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix12449
  | decide +kernel

theorem ok_root_7_6_11_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.l.r T5_11.l.r suffix12449 = some suffix12479 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.l.r T5_11.l.r ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix12479
  | decide +kernel

theorem ok_root_7_6_11_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.l.l T5_11.l.l suffix12479 = some suffix12505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.l.l T5_11.l.l ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix12505
  | decide +kernel

theorem ok_root_7_6_11_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.l.l T5_11.l.r suffix12505 = some suffix12506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.l.l T5_11.l.r ([2868253205510819158] ++ tail) = some tail from by
      intro tail
      rfl) suffix12506
  | decide +kernel

theorem ok_root_7_6_11_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.l.r T5_11.l.l suffix12506 = some suffix12539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.l.r T5_11.l.l ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix12539
  | decide +kernel

theorem ok_root_7_6_11_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.l.r T5_11.l.r suffix12539 = some suffix12570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.l.r T5_11.l.r ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix12570
  | decide +kernel

theorem ok_root_7_6_11_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.l.l T5_11.l.l suffix12570 = some suffix12597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.l.l T5_11.l.l ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix12597
  | decide +kernel

theorem ok_root_7_6_11_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.l.l T5_11.l.r suffix12597 = some suffix12630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.l.l T5_11.l.r ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 4610082436908593450, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix12630
  | decide +kernel

theorem ok_root_7_6_11_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.l.r T5_11.l.l suffix12630 = some suffix12661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.l.r T5_11.l.l ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix12661
  | decide +kernel

theorem ok_root_7_6_11_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.l.r T5_11.l.r suffix12661 = some suffix12694 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.l.r T5_11.l.r ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix12694
  | decide +kernel

theorem ok_root_7_6_11_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.l.l T5_11.l.l suffix12694 = some suffix12708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.l.l T5_11.l.l ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix12708
  | decide +kernel

theorem ok_root_7_6_11_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.l.l T5_11.l.r suffix12708 = some suffix12734 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.l.l T5_11.l.r ([0, 435, 435, 435, 435, 435, 967, 435, 435, 435, 967, 435, 435, 9, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix12734
  | decide +kernel

theorem ok_root_7_6_11_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.l.r T5_11.l.l suffix12734 = some suffix12766 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.l.r T5_11.l.l ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix12766
  | decide +kernel

theorem ok_root_7_6_11_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.l.r T5_11.l.r suffix12766 = some suffix12799 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.l.r T5_11.l.r ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix12799
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_00
