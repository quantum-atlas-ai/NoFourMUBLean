import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_07.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_7_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_7.r T3_2.r T4_7.l T5_10.l suffix3100 = some suffix3197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_7.r T3_2.r T4_7.l T5_10.l ([0, 2822837782758924758, 3219049014299500550, 2399648951182902150, 2642843331236979302, 3029968181086757078, 3236962472034918406, 2732792178197176934, 2957980955751014702, 9, 3191776719495012950, 2363488212868957426, 2624609030602777690, 2948780242525094494, 3290935067159109894, 2660637827177718710, 2894772231385375454, 2750903334149349462, 3047644565720227846, 2147676070494151310, 0, 807, 807, 807, 807, 2840852180815790606, 807, 2543772934974677758, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 1, 807, 2435853669538660942, 807, 807, 807, 807, 807, 807, 807, 807, 807, 1, 1, 2633862520001773910, 2903973133456039942, 2669627434741179014, 3137601840269476158, 2111436167401628762, 0, 255, 807, 255, 255, 807, 807, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 807, 807, 255, 255, 807, 807, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 2930809824589914446, 3299819353006399494, 2534633794685076222, 2849815400016216470] ++ tail) = some tail from by
      intro tail
      rfl) suffix3197
  | decide +kernel

theorem ok_root_2_7_10_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_7.l.l T5_10.r.l suffix3198 = some suffix3199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_7.l.l T5_10.r.l ([3547122058139869190] ++ tail) = some tail from by
      intro tail
      rfl) suffix3199
  | decide +kernel

theorem ok_root_2_7_10_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_7.l.l T5_10.r.r suffix3199 = some suffix3200 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_7.l.l T5_10.r.r ([4050488226515542022] ++ tail) = some tail from by
      intro tail
      rfl) suffix3200
  | decide +kernel

theorem ok_root_2_7_10_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_7.l.r T5_10.r.l suffix3200 = some suffix3233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_7.l.r T5_10.r.l ([0, 807, 807, 807, 807, 3308914281028174254, 3700516342561407078, 3002832233978782406, 3308923077163041246, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807] ++ tail) = some tail from by
      intro tail
      rfl) suffix3233
  | decide +kernel

theorem ok_root_2_7_10_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_7.l.r T5_10.r.r suffix3233 = some suffix3266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_7.l.r T5_10.r.r ([0, 807, 4608538258141995286, 179, 179, 1, 1, 179, 179, 807, 4536098266211636142, 807, 179, 4294217695355560118, 4608652362647200046, 3907338878253269462, 4347883028250870262, 807, 807, 179, 179, 807, 1, 807, 179, 807, 807, 807, 807, 807, 807, 807, 807] ++ tail) = some tail from by
      intro tail
      rfl) suffix3266
  | decide +kernel

theorem ok_root_2_7_10_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_7.l.l T5_10.r.l suffix3266 = some suffix3267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_7.l.l T5_10.r.l ([3416675980988104710] ++ tail) = some tail from by
      intro tail
      rfl) suffix3267
  | decide +kernel

theorem ok_root_2_7_10_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_7.l.l T5_10.r.r suffix3267 = some suffix3268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_7.l.l T5_10.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3268
  | decide +kernel

theorem ok_root_2_7_10_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_7.l.r T5_10.r.l suffix3268 = some suffix3269 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_7.l.r T5_10.r.l ([3291018870309535750] ++ tail) = some tail from by
      intro tail
      rfl) suffix3269
  | decide +kernel

theorem ok_root_2_7_10_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_7.l.r T5_10.r.r suffix3269 = some suffix3270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_7.l.r T5_10.r.r ([3601103843781607430] ++ tail) = some tail from by
      intro tail
      rfl) suffix3270
  | decide +kernel

theorem ok_root_2_7_10_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_7.l.l T5_10.r.l suffix3270 = some suffix3271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_7.l.l T5_10.r.l ([3618827757277340278] ++ tail) = some tail from by
      intro tail
      rfl) suffix3271
  | decide +kernel

theorem ok_root_2_7_10_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_7.l.l T5_10.r.r suffix3271 = some suffix3272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_7.l.l T5_10.r.r ([4194005349445841702] ++ tail) = some tail from by
      intro tail
      rfl) suffix3272
  | decide +kernel

theorem ok_root_2_7_10_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_7.l.r T5_10.r.l suffix3272 = some suffix3304 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_7.l.r T5_10.r.l ([0, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 9, 9, 9, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 255, 807, 807, 807, 255, 807] ++ tail) = some tail from by
      intro tail
      rfl) suffix3304
  | decide +kernel

theorem ok_root_2_7_10_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_7.l.r T5_10.r.r suffix3304 = some suffix3335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_7.l.r T5_10.r.r ([0, 807, 4292737009673819666, 807, 807, 4122790964862771982, 4500258353264534406, 807, 4140409934322832514, 807, 807, 3770649263437035690, 9, 9, 3987076711342208634, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807] ++ tail) = some tail from by
      intro tail
      rfl) suffix3335
  | decide +kernel

theorem ok_root_2_7_10_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_7.l.l T5_10.r.l suffix3335 = some suffix3336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_7.l.l T5_10.r.l ([3736307980310847494] ++ tail) = some tail from by
      intro tail
      rfl) suffix3336
  | decide +kernel

theorem ok_root_2_7_10_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_7.l.l T5_10.r.r suffix3336 = some suffix3337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_7.l.l T5_10.r.r ([4239709204327022598] ++ tail) = some tail from by
      intro tail
      rfl) suffix3337
  | decide +kernel

theorem ok_root_2_7_10_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_7.l.r T5_10.r.l suffix3337 = some suffix3338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_7.l.r T5_10.r.l ([3371929491849945462] ++ tail) = some tail from by
      intro tail
      rfl) suffix3338
  | decide +kernel

theorem ok_root_2_7_10_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_7.l.r T5_10.r.r suffix3338 = some suffix3339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_7.l.r T5_10.r.r ([4078089228714172598] ++ tail) = some tail from by
      intro tail
      rfl) suffix3339
  | decide +kernel

theorem ok_root_2_7_10_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_7.l.l T5_10.r.l suffix3339 = some suffix3340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_7.l.l T5_10.r.l ([3425164927971958790] ++ tail) = some tail from by
      intro tail
      rfl) suffix3340
  | decide +kernel

theorem ok_root_2_7_10_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_7.l.l T5_10.r.r suffix3340 = some suffix3341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_7.l.l T5_10.r.r ([3968931676014387206] ++ tail) = some tail from by
      intro tail
      rfl) suffix3341
  | decide +kernel

theorem ok_root_2_7_10_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_7.l.r T5_10.r.l suffix3341 = some suffix3374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_7.l.r T5_10.r.l ([0, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807] ++ tail) = some tail from by
      intro tail
      rfl) suffix3374
  | decide +kernel

theorem ok_root_2_7_10_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_7.l.r T5_10.r.r suffix3374 = some suffix3407 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_7.l.r T5_10.r.r ([0, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807] ++ tail) = some tail from by
      intro tail
      rfl) suffix3407
  | decide +kernel

theorem ok_root_2_7_10_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_7.l.l T5_10.r.l suffix3407 = some suffix3408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_7.l.l T5_10.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3408
  | decide +kernel

theorem ok_root_2_7_10_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_7.l.l T5_10.r.r suffix3408 = some suffix3409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_7.l.l T5_10.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3409
  | decide +kernel

theorem ok_root_2_7_10_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_7.l.r T5_10.r.l suffix3409 = some suffix3439 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_7.l.r T5_10.r.l ([0, 1, 1, 3210094642312749062, 807, 1, 1, 1, 807, 807, 807, 807, 1, 1, 3309077008523051054, 3493377525402116102, 1, 807, 807, 807, 1, 1, 807, 807, 807, 807, 1, 1, 3245943359812939782, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3439
  | decide +kernel

theorem ok_root_2_7_10_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_7.l.r T5_10.r.r suffix3439 = some suffix3440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_7.l.r T5_10.r.r ([3537640783679700998] ++ tail) = some tail from by
      intro tail
      rfl) suffix3440
  | decide +kernel

theorem ok_root_2_7_10_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_7.l.l T5_10.r.l suffix3440 = some suffix3441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_7.l.l T5_10.r.l ([3771545949530906838] ++ tail) = some tail from by
      intro tail
      rfl) suffix3441
  | decide +kernel

theorem ok_root_2_7_10_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_7.l.l T5_10.r.r suffix3441 = some suffix3442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_7.l.l T5_10.r.r ([4607418147968016750] ++ tail) = some tail from by
      intro tail
      rfl) suffix3442
  | decide +kernel

theorem ok_root_2_7_10_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_7.l.r T5_10.r.l suffix3442 = some suffix3475 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_7.l.r T5_10.r.l ([0, 807, 807, 807, 807, 807, 807, 807, 807, 255, 807, 255, 807, 255, 807, 255, 255, 807, 807, 807, 807, 807, 807, 807, 807, 255, 807, 255, 255, 255, 807, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix3475
  | decide +kernel

theorem ok_root_2_7_10_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_7.l.r T5_10.r.r suffix3475 = some suffix3508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_7.l.r T5_10.r.r ([0, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807] ++ tail) = some tail from by
      intro tail
      rfl) suffix3508
  | decide +kernel

theorem ok_root_2_7_10_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_7.l.l T5_10.r.l suffix3508 = some suffix3509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_7.l.l T5_10.r.l ([3636868766801174534] ++ tail) = some tail from by
      intro tail
      rfl) suffix3509
  | decide +kernel

theorem ok_root_2_7_10_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_7.l.l T5_10.r.r suffix3509 = some suffix3510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_7.l.l T5_10.r.r ([4158178930574123014] ++ tail) = some tail from by
      intro tail
      rfl) suffix3510
  | decide +kernel

theorem ok_root_2_7_10_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_7.l.r T5_10.r.l suffix3510 = some suffix3543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_7.l.r T5_10.r.l ([0, 807, 807, 807, 807, 3574477194164641798, 3772204998581673990, 3281936663653761318, 3664461268756594694, 807, 807, 255, 807, 3628397175880753326, 4015258426616963078, 3281813518510555670, 3763399611711275198, 807, 807, 807, 807, 1, 1, 3336032652819816454, 807, 255, 807, 255, 255, 3664355767221886982, 3943007739095588870, 255, 807] ++ tail) = some tail from by
      intro tail
      rfl) suffix3543
  | decide +kernel

theorem ok_root_2_7_10_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_7.l.r T5_10.r.r suffix3543 = some suffix3576 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_7.l.r T5_10.r.r ([0, 807, 807, 807, 807, 1, 1, 3952120422730317830, 4320686113361895430, 807, 807, 807, 807, 4356864044924370950, 4608279082250027198, 4303163442000445446, 4608503056397394134, 807, 807, 807, 807, 1, 1, 807, 807, 807, 807, 807, 807, 4302583822650089478, 4607989300412522654, 807, 807] ++ tail) = some tail from by
      intro tail
      rfl) suffix3576
  | decide +kernel

theorem ok_root_2_7_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_7.r T3_2.r T4_7.l T5_10.r suffix3197 = some suffix3576 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_7.r T3_2.r T4_7.l T5_10.r suffix3198 = some suffix3576
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3339)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3270)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3266)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3200)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3199)
            · exact ok_root_2_7_10_b29_b0
            · exact ok_root_2_7_10_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3233)
            · exact ok_root_2_7_10_b29_b2
            · exact ok_root_2_7_10_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3268)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3267)
            · exact ok_root_2_7_10_b29_b4
            · exact ok_root_2_7_10_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3269)
            · exact ok_root_2_7_10_b29_b6
            · exact ok_root_2_7_10_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3335)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3272)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3271)
            · exact ok_root_2_7_10_b29_b8
            · exact ok_root_2_7_10_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3304)
            · exact ok_root_2_7_10_b29_b10
            · exact ok_root_2_7_10_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3337)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3336)
            · exact ok_root_2_7_10_b29_b12
            · exact ok_root_2_7_10_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3338)
            · exact ok_root_2_7_10_b29_b14
            · exact ok_root_2_7_10_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3440)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3407)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3341)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3340)
            · exact ok_root_2_7_10_b29_b16
            · exact ok_root_2_7_10_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3374)
            · exact ok_root_2_7_10_b29_b18
            · exact ok_root_2_7_10_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3409)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3408)
            · exact ok_root_2_7_10_b29_b20
            · exact ok_root_2_7_10_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3439)
            · exact ok_root_2_7_10_b29_b22
            · exact ok_root_2_7_10_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3508)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3442)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3441)
            · exact ok_root_2_7_10_b29_b24
            · exact ok_root_2_7_10_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3475)
            · exact ok_root_2_7_10_b29_b26
            · exact ok_root_2_7_10_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3510)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3509)
            · exact ok_root_2_7_10_b29_b28
            · exact ok_root_2_7_10_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3543)
            · exact ok_root_2_7_10_b29_b30
            · exact ok_root_2_7_10_b29_b31

theorem ok_root_2_7_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_7.r T3_2.r T4_7.r T5_10.l suffix3576 = some suffix3602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_7.r T3_2.r T4_7.r T5_10.l ([0, 1931450511629059346, 2048632062971462762, 1373391185818969682, 2417628165085610942, 2570803329016275686, 2138607298210686074, 1922311371112891978, 2048429753057977882, 1418216076119713730, 13, 2516610600023573602, 2102446559938676178, 1418427182126621850, 1427636760223597454, 630500123770250994, 2183660886737806094, 2363919221025259934, 1634661536535331806, 1454218484843284002, 1481345635916481994, 522413398279989362, 2111453759227266178, 2282616933413495726, 1589238512432465410, 1607384852328850850] ++ tail) = some tail from by
      intro tail
      rfl) suffix3602
  | decide +kernel

theorem ok_root_2_7_10_b31_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_7.r.l T5_10.r.l suffix3603 = some suffix3636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_7.r.l T5_10.r.l ([0, 807, 39, 39, 39, 2696745788891292606, 179, 39, 39, 39, 39, 39, 39, 2696640235934123162, 39, 39, 39, 807, 179, 39, 39, 807, 807, 39, 39, 807, 39, 39, 39, 807, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix3636
  | decide +kernel

theorem ok_root_2_7_10_b31_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_7.r.l T5_10.r.r suffix3636 = some suffix3669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_7.r.l T5_10.r.r ([0, 179, 179, 39, 39, 179, 179, 39, 39, 39, 179, 39, 39, 39, 179, 39, 39, 179, 179, 39, 39, 179, 179, 39, 39, 39, 179, 39, 39, 39, 179, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix3669
  | decide +kernel

theorem ok_root_2_7_10_b31_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_7.r.r T5_10.r.l suffix3669 = some suffix3702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_7.r.r T5_10.r.l ([0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix3702
  | decide +kernel

theorem ok_root_2_7_10_b31_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_7.r.r T5_10.r.r suffix3702 = some suffix3735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_7.r.r T5_10.r.r ([0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix3735
  | decide +kernel

theorem ok_root_2_7_10_b31_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_7.r.l T5_10.r.l suffix3735 = some suffix3736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_7.r.l T5_10.r.l ([2868032108455510406] ++ tail) = some tail from by
      intro tail
      rfl) suffix3736
  | decide +kernel

theorem ok_root_2_7_10_b31_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_7.r.l T5_10.r.r suffix3736 = some suffix3769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_7.r.l T5_10.r.r ([0, 179, 179, 39, 179, 3511637836793815102, 3727450296870871046, 3228047399610589526, 179, 3443890328629805614, 179, 39, 39, 3493491497039716670, 3970556432769966086, 39, 179, 179, 179, 39, 39, 3484458252667527174, 1, 3327179393606762502, 179, 3628511525056405702, 179, 39, 39, 3646578751470960646, 3925257060126040070, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix3769
  | decide +kernel

theorem ok_root_2_7_10_b31_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_7.r.r T5_10.r.l suffix3769 = some suffix3770 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_7.r.r T5_10.r.l ([2318821652099974054] ++ tail) = some tail from by
      intro tail
      rfl) suffix3770
  | decide +kernel

theorem ok_root_2_7_10_b31_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_7.r.r T5_10.r.r suffix3770 = some suffix3803 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_7.r.r T5_10.r.r ([0, 39, 39, 39, 39, 39, 179, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix3803
  | decide +kernel

theorem ok_root_2_7_10_b31_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_7.r.l T5_10.r.l suffix3803 = some suffix3836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_7.r.l T5_10.r.l ([0, 807, 39, 39, 39, 2705541882248455538, 39, 39, 39, 807, 807, 39, 39, 2723463921965434442, 3029479998518068810, 39, 39, 807, 39, 39, 39, 807, 39, 39, 39, 255, 807, 39, 39, 255, 807, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix3836
  | decide +kernel

theorem ok_root_2_7_10_b31_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_7.r.l T5_10.r.r suffix3836 = some suffix3869 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_7.r.l T5_10.r.r ([0, 39, 179, 39, 39, 39, 3744532731247072658, 39, 39, 807, 3361252534046955914, 39, 39, 3308149476854404794, 3636191562729748322, 39, 39, 39, 807, 39, 39, 39, 39, 39, 39, 807, 807, 39, 39, 39, 807, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix3869
  | decide +kernel

theorem ok_root_2_7_10_b31_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_7.r.r T5_10.r.l suffix3869 = some suffix3870 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_7.r.r T5_10.r.l ([1481336839990446146] ++ tail) = some tail from by
      intro tail
      rfl) suffix3870
  | decide +kernel

theorem ok_root_2_7_10_b31_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_7.r.r T5_10.r.r suffix3870 = some suffix3903 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_7.r.r T5_10.r.r ([0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix3903
  | decide +kernel

theorem ok_root_2_7_10_b31_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_7.r.l T5_10.r.l suffix3903 = some suffix3904 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_7.r.l T5_10.r.l ([2831757021049529254] ++ tail) = some tail from by
      intro tail
      rfl) suffix3904
  | decide +kernel

theorem ok_root_2_7_10_b31_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_7.r.l T5_10.r.r suffix3904 = some suffix3937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_7.r.l T5_10.r.r ([0, 3493245206837044054, 3979036115953181462, 39, 39, 3520372357491425846, 4078414091358478614, 39, 39, 3529054179057501346, 3843638191069312290, 39, 39, 3565250024300086070, 4024080856780333814, 39, 39, 39, 4302943677331325414, 39, 39, 3691447570697314574, 4303321651415736326, 39, 39, 807, 4059450599657182370, 39, 39, 3745288456354251326, 4275974761635979782, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix3937
  | decide +kernel

theorem ok_root_2_7_10_b31_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_7.r.r T5_10.r.l suffix3937 = some suffix3938 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_7.r.r T5_10.r.l ([2282572952998225282] ++ tail) = some tail from by
      intro tail
      rfl) suffix3938
  | decide +kernel

theorem ok_root_2_7_10_b31_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_7.r.r T5_10.r.r suffix3938 = some suffix3971 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_7.r.r T5_10.r.r ([0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix3971
  | decide +kernel

theorem ok_root_2_7_10_b31_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_7.r.l T5_10.r.l suffix3971 = some suffix4004 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_7.r.l T5_10.r.l ([0, 807, 807, 807, 39, 807, 807, 807, 39, 807, 807, 39, 39, 807, 807, 39, 39, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix4004
  | decide +kernel

theorem ok_root_2_7_10_b31_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_7.r.l T5_10.r.r suffix4004 = some suffix4037 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_7.r.l T5_10.r.r ([0, 179, 179, 39, 179, 179, 179, 39, 39, 807, 179, 39, 39, 807, 179, 39, 39, 807, 807, 807, 179, 807, 807, 807, 179, 807, 807, 39, 179, 807, 807, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix4037
  | decide +kernel

theorem ok_root_2_7_10_b31_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_7.r.r T5_10.r.l suffix4037 = some suffix4070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_7.r.r T5_10.r.l ([0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 333263212993579050, 807, 8942733291858314, 39, 1017809862718125458, 39, 540428611211130722, 39, 807, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix4070
  | decide +kernel

theorem ok_root_2_7_10_b31_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_7.r.r T5_10.r.r suffix4070 = some suffix4103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_7.r.r T5_10.r.r ([0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 179, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix4103
  | decide +kernel

theorem ok_root_2_7_10_b31_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_7.r.l T5_10.r.l suffix4103 = some suffix4136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_7.r.l T5_10.r.l ([0, 2868058496319856902, 3165076366902210566, 2453956028860973614, 2733161613546901702, 3075144914366935102, 3254990175745363974, 2769058469254295870, 3030196930403799046, 807, 807, 2408779295308284782, 39, 3002981767342506326, 3336107428099792902, 2696895322250830430, 2958024935830561086, 2796124219030999046, 807, 2256184672939176150, 2553088451783831558, 3003034861254717446, 1, 2697229607693127686, 2894983877572849670, 807, 807, 807, 807, 3012129703922364446, 3245890763450568710, 2607025639625183582, 2922128225879748614] ++ tail) = some tail from by
      intro tail
      rfl) suffix4136
  | decide +kernel

theorem ok_root_2_7_10_b31_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_7.r.l T5_10.r.r suffix4136 = some suffix4169 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_7.r.l T5_10.r.r ([0, 3425753548387745798, 179, 39, 179, 1, 1, 3236945171089297414, 179, 807, 807, 39, 39, 3574310523248631814, 3879948934267502598, 39, 39, 807, 3690508512853700614, 2912686697109598214, 179, 1, 1, 3137699419876872198, 3425358638132572166, 807, 807, 39, 39, 3502051142570897414, 3834640846975631366, 3236778311391858694, 3618828558470885382] ++ tail) = some tail from by
      intro tail
      rfl) suffix4169
  | decide +kernel

theorem ok_root_2_7_10_b31_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_7.r.r T5_10.r.l suffix4169 = some suffix4202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_7.r.r T5_10.r.l ([0, 1994861545576756054, 39, 39, 39, 2417962416138670646, 2625145591125192974, 2021865551104668470, 39, 39, 39, 39, 39, 2354797672313676630, 39, 39, 39, 1652816955213034262, 1787925175627133414, 1134903332795929890, 39, 2211166268801192214, 2445221765467320326, 1688845700700820214, 1814946678952382982, 1553737540466496538, 39, 39, 39, 2138915160976421526, 39, 1598773510911783910, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix4202
  | decide +kernel

theorem ok_root_2_7_10_b31_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_7.r.r T5_10.r.r suffix4202 = some suffix4235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_7.r.r T5_10.r.r ([0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 2732907419187998726, 179, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix4235
  | decide +kernel

theorem ok_root_2_7_10_b31_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_7.r.l T5_10.r.l suffix4235 = some suffix4268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_7.r.l T5_10.r.l ([0, 807, 807, 39, 39, 807, 807, 39, 39, 255, 255, 255, 39, 255, 255, 39, 39, 807, 807, 807, 39, 255, 807, 807, 39, 255, 255, 255, 255, 255, 255, 255, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix4268
  | decide +kernel

theorem ok_root_2_7_10_b31_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_7.r.l T5_10.r.r suffix4268 = some suffix4301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_7.r.l T5_10.r.r ([0, 807, 807, 39, 39, 39, 807, 39, 39, 807, 807, 39, 39, 807, 807, 39, 39, 807, 807, 39, 39, 807, 807, 39, 39, 807, 807, 39, 39, 807, 807, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix4301
  | decide +kernel

theorem ok_root_2_7_10_b31_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_7.r.r T5_10.r.l suffix4301 = some suffix4334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_7.r.r T5_10.r.l ([0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 255, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix4334
  | decide +kernel

theorem ok_root_2_7_10_b31_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_7.r.r T5_10.r.r suffix4334 = some suffix4367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_7.r.r T5_10.r.r ([0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix4367
  | decide +kernel

theorem ok_root_2_7_10_b31_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_7.r.l T5_10.r.l suffix4367 = some suffix4400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_7.r.l T5_10.r.l ([0, 807, 807, 39, 39, 2966838621264986702, 3317956664596431142, 2651753773007389526, 39, 255, 255, 255, 39, 255, 3326805534394507854, 255, 39, 807, 807, 807, 39, 2948938571839242590, 807, 2543834507563016862, 807, 255, 255, 255, 39, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix4400
  | decide +kernel

theorem ok_root_2_7_10_b31_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_7.r.l T5_10.r.r suffix4400 = some suffix4433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_7.r.l T5_10.r.r ([0, 807, 807, 39, 39, 3808400646666223622, 4248944839487774726, 39, 39, 807, 807, 39, 39, 807, 4608801690061914326, 39, 39, 807, 807, 39, 39, 807, 807, 39, 39, 807, 807, 39, 39, 807, 807, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix4433
  | decide +kernel

theorem ok_root_2_7_10_b31_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_7.r.r T5_10.r.l suffix4433 = some suffix4466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_7.r.r T5_10.r.l ([0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 2093729631355855830, 39, 39, 39, 39, 39, 39, 39, 255, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix4466
  | decide +kernel

theorem ok_root_2_7_10_b31_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_7.r.r T5_10.r.r suffix4466 = some suffix4499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_7.r.r T5_10.r.r ([0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix4499
  | decide +kernel

theorem ok_root_2_7_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.r T2_7.r T3_2.r T4_7.r T5_10.r suffix3602 = some suffix4499 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_7.r T3_2.r T4_7.r T5_10.r suffix3603 = some suffix4499
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3971)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3803)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3735)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3669)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3636)
            · exact ok_root_2_7_10_b31_b0
            · exact ok_root_2_7_10_b31_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3702)
            · exact ok_root_2_7_10_b31_b2
            · exact ok_root_2_7_10_b31_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3769)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3736)
            · exact ok_root_2_7_10_b31_b4
            · exact ok_root_2_7_10_b31_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3770)
            · exact ok_root_2_7_10_b31_b6
            · exact ok_root_2_7_10_b31_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3903)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3869)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3836)
            · exact ok_root_2_7_10_b31_b8
            · exact ok_root_2_7_10_b31_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3870)
            · exact ok_root_2_7_10_b31_b10
            · exact ok_root_2_7_10_b31_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3937)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3904)
            · exact ok_root_2_7_10_b31_b12
            · exact ok_root_2_7_10_b31_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3938)
            · exact ok_root_2_7_10_b31_b14
            · exact ok_root_2_7_10_b31_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4235)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4103)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4037)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4004)
            · exact ok_root_2_7_10_b31_b16
            · exact ok_root_2_7_10_b31_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4070)
            · exact ok_root_2_7_10_b31_b18
            · exact ok_root_2_7_10_b31_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4169)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4136)
            · exact ok_root_2_7_10_b31_b20
            · exact ok_root_2_7_10_b31_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4202)
            · exact ok_root_2_7_10_b31_b22
            · exact ok_root_2_7_10_b31_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4367)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4301)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4268)
            · exact ok_root_2_7_10_b31_b24
            · exact ok_root_2_7_10_b31_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4334)
            · exact ok_root_2_7_10_b31_b26
            · exact ok_root_2_7_10_b31_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4433)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4400)
            · exact ok_root_2_7_10_b31_b28
            · exact ok_root_2_7_10_b31_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4466)
            · exact ok_root_2_7_10_b31_b30
            · exact ok_root_2_7_10_b31_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_07
