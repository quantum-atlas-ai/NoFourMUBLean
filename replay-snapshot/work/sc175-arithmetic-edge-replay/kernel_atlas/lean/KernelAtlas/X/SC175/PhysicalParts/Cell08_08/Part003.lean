import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell08_08.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_0_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_8.l T3_9.l T4_0.l T5_5.l suffix2256 = some suffix2269 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_8.l T3_9.l T4_0.l T5_5.l ([0, 1551871602171844418, 826739676448668194, 2370788193252267106, 1604745961005086866, 1079538681237944162, 21, 681335532252296346, 5752157722048070, 1704712570360141858, 1308870547361749034, 1875875628515595834, 1263289644292167906] ++ tail) = some tail from by
      intro tail
      rfl) suffix2269
  | decide +kernel

theorem ok_root_9_0_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_8.l T3_9.l T4_0.l T5_5.r suffix2269 = some suffix2272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_8.l T3_9.l T4_0.l T5_5.r ([0, 969536155959585998, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2272
  | decide +kernel

theorem ok_root_9_0_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_8.l T3_9.l T4_0.r T5_5.l suffix2272 = some suffix2277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_8.l T3_9.l T4_0.r T5_5.l ([0, 3599114446447833206, 3080550102841853282, 2848239500532904246, 121861071676777238] ++ tail) = some tail from by
      intro tail
      rfl) suffix2277
  | decide +kernel

theorem ok_root_9_0_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_8.l T3_9.l T4_0.r T5_5.r suffix2277 = some suffix2279 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_8.l T3_9.l T4_0.r T5_5.r ([0, 18665308368508442] ++ tail) = some tail from by
      intro tail
      rfl) suffix2279
  | decide +kernel

theorem ok_root_9_0_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_8.l T3_9.r T4_0.l T5_5.l suffix2279 = some suffix2284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_8.l T3_9.r T4_0.l T5_5.l ([0, 21, 1318387284768191770, 21, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2284
  | decide +kernel

theorem ok_root_9_0_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_8.l T3_9.r T4_0.l T5_5.r suffix2284 = some suffix2284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_8.l T3_9.r T4_0.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2284
  | decide +kernel

theorem ok_root_9_0_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_8.l T3_9.r T4_0.r T5_5.l suffix2284 = some suffix2287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_8.l T3_9.r T4_0.r T5_5.l ([0, 5, 5716291218244610] ++ tail) = some tail from by
      intro tail
      rfl) suffix2287
  | decide +kernel

theorem ok_root_9_0_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_8.l T3_9.r T4_0.r T5_5.r suffix2287 = some suffix2288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_8.l T3_9.r T4_0.r T5_5.r ([5628592372401778] ++ tail) = some tail from by
      intro tail
      rfl) suffix2288
  | decide +kernel

theorem ok_root_9_0_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_8.r T3_9.l T4_0.l T5_5.l suffix2288 = some suffix2289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_8.r T3_9.l T4_0.l T5_5.l ([1307771469525850570] ++ tail) = some tail from by
      intro tail
      rfl) suffix2289
  | decide +kernel

theorem ok_root_9_0_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_8.r T3_9.l T4_0.l T5_5.r suffix2289 = some suffix2289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_8.r T3_9.l T4_0.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2289
  | decide +kernel

theorem ok_root_9_0_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_8.r T3_9.l T4_0.r T5_5.l suffix2289 = some suffix2289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_8.r T3_9.l T4_0.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2289
  | decide +kernel

theorem ok_root_9_0_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_8.r T3_9.l T4_0.r T5_5.r suffix2289 = some suffix2289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_8.r T3_9.l T4_0.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2289
  | decide +kernel

theorem ok_root_9_0_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_8.r T3_9.r T4_0.l T5_5.l suffix2289 = some suffix2290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_8.r T3_9.r T4_0.l T5_5.l ([151304851760871882] ++ tail) = some tail from by
      intro tail
      rfl) suffix2290
  | decide +kernel

theorem ok_root_9_0_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_8.r T3_9.r T4_0.l T5_5.r suffix2290 = some suffix2290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_8.r T3_9.r T4_0.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2290
  | decide +kernel

theorem ok_root_9_0_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_8.r T3_9.r T4_0.r T5_5.l suffix2290 = some suffix2291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_8.r T3_9.r T4_0.r T5_5.l ([1469539992215746186] ++ tail) = some tail from by
      intro tail
      rfl) suffix2291
  | decide +kernel

theorem ok_root_9_0_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_8.r T3_9.r T4_0.r T5_5.r suffix2291 = some suffix2291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_8.r T3_9.r T4_0.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2291
  | decide +kernel

theorem ok_root_9_0_5_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.l.l T5_5.l.l suffix2292 = some suffix2325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.l.l T5_5.l.l ([0, 279, 743, 279, 279, 279, 279, 279, 279, 1207, 1452528746621966650, 279, 1902457881189603418, 1207, 1207, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 1207, 1207, 279, 279, 279, 1207, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix2325
  | decide +kernel

theorem ok_root_9_0_5_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.l.l T5_5.l.r suffix2325 = some suffix2356 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.l.l T5_5.l.r ([0, 743, 743, 743, 743, 743, 743, 279, 743, 1078686237602958090, 1524023888922315418, 13, 21, 1209352062009096730, 21, 743, 743, 279, 743, 743, 743, 279, 743, 743, 743, 743, 743, 743, 743, 279, 743] ++ tail) = some tail from by
      intro tail
      rfl) suffix2356
  | decide +kernel

theorem ok_root_9_0_5_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.l.r T5_5.l.l suffix2356 = some suffix2389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.l.r T5_5.l.l ([0, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix2389
  | decide +kernel

theorem ok_root_9_0_5_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.l.r T5_5.l.r suffix2389 = some suffix2421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.l.r T5_5.l.r ([0, 279, 743, 279, 13, 279, 743, 279, 743, 2144768949528275418, 13, 13, 279, 1199589137488243806, 279, 2054529831691045642, 279, 743, 279, 743, 279, 279, 279, 279, 279, 743, 279, 2675155768169303102, 279, 743, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix2421
  | decide +kernel

theorem ok_root_9_0_5_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.l.l T5_5.l.l suffix2421 = some suffix2454 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.l.l T5_5.l.l ([0, 279, 279, 279, 279, 279, 21, 279, 279, 1207, 1207, 279, 279, 21, 21, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 1207, 279, 279, 1207, 1207, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix2454
  | decide +kernel

theorem ok_root_9_0_5_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.l.l T5_5.l.r suffix2454 = some suffix2471 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.l.l T5_5.l.r ([0, 743, 279, 21, 21, 21, 21, 743, 279, 743, 279, 1207, 743, 279, 743, 1207, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix2471
  | decide +kernel

theorem ok_root_9_0_5_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.l.r T5_5.l.l suffix2471 = some suffix2504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.l.r T5_5.l.l ([0, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix2504
  | decide +kernel

theorem ok_root_9_0_5_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.l.r T5_5.l.r suffix2504 = some suffix2535 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.l.r T5_5.l.r ([0, 279, 743, 279, 279, 279, 279, 279, 279, 21, 279, 1415770578256399082, 279, 279, 21, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix2535
  | decide +kernel

theorem ok_root_9_0_5_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.l.l T5_5.l.l suffix2535 = some suffix2536 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.l.l T5_5.l.l ([1677400933454297322] ++ tail) = some tail from by
      intro tail
      rfl) suffix2536
  | decide +kernel

theorem ok_root_9_0_5_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.l.l T5_5.l.r suffix2536 = some suffix2537 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.l.l T5_5.l.r ([916143569652878430] ++ tail) = some tail from by
      intro tail
      rfl) suffix2537
  | decide +kernel

theorem ok_root_9_0_5_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.l.r T5_5.l.l suffix2537 = some suffix2538 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.l.r T5_5.l.l ([2631051812546303658] ++ tail) = some tail from by
      intro tail
      rfl) suffix2538
  | decide +kernel

theorem ok_root_9_0_5_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.l.r T5_5.l.r suffix2538 = some suffix2539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.l.r T5_5.l.r ([2027244351144823554] ++ tail) = some tail from by
      intro tail
      rfl) suffix2539
  | decide +kernel

theorem ok_root_9_0_5_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.l.l T5_5.l.l suffix2539 = some suffix2540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.l.l T5_5.l.l ([1133203825154824386] ++ tail) = some tail from by
      intro tail
      rfl) suffix2540
  | decide +kernel

theorem ok_root_9_0_5_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.l.l T5_5.l.r suffix2540 = some suffix2541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.l.l T5_5.l.r ([295578631410908090] ++ tail) = some tail from by
      intro tail
      rfl) suffix2541
  | decide +kernel

theorem ok_root_9_0_5_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.l.r T5_5.l.l suffix2541 = some suffix2566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.l.r T5_5.l.l ([0, 279, 1207, 279, 279, 5, 1570017692968662834, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 1207, 1207, 1207, 1207, 1207, 1207, 1207, 1207] ++ tail) = some tail from by
      intro tail
      rfl) suffix2566
  | decide +kernel

theorem ok_root_9_0_5_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.l.r T5_5.l.r suffix2566 = some suffix2585 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.l.r T5_5.l.r ([0, 1533505578984470794, 2064402784181311474, 21, 1704738932869527466, 279, 1207, 279, 1207, 279, 1207, 279, 279, 1207, 1207, 1207, 1207, 1207, 1207] ++ tail) = some tail from by
      intro tail
      rfl) suffix2585
  | decide +kernel

theorem ok_root_9_0_5_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.l.l T5_5.l.l suffix2585 = some suffix2618 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.l.l T5_5.l.l ([0, 279, 279, 279, 279, 279, 279, 279, 279, 363, 1207, 279, 279, 279, 1207, 279, 279, 279, 363, 279, 279, 279, 279, 279, 279, 363, 363, 279, 279, 363, 363, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix2618
  | decide +kernel

theorem ok_root_9_0_5_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.l.l T5_5.l.r suffix2618 = some suffix2651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.l.l T5_5.l.r ([0, 743, 743, 279, 743, 743, 743, 279, 743, 743, 743, 743, 743, 743, 743, 279, 743, 687, 687, 279, 687, 743, 743, 279, 743, 1207, 743, 743, 743, 743, 743, 279, 743] ++ tail) = some tail from by
      intro tail
      rfl) suffix2651
  | decide +kernel

theorem ok_root_9_0_5_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.l.r T5_5.l.l suffix2651 = some suffix2684 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.l.r T5_5.l.l ([0, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix2684
  | decide +kernel

theorem ok_root_9_0_5_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.l.r T5_5.l.r suffix2684 = some suffix2717 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.l.r T5_5.l.r ([0, 279, 743, 279, 279, 279, 279, 279, 279, 279, 743, 279, 2828268973622557886, 279, 279, 279, 279, 279, 743, 279, 279, 279, 279, 279, 279, 279, 743, 279, 743, 279, 279, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix2717
  | decide +kernel

theorem ok_root_9_0_5_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.l.l T5_5.l.l suffix2717 = some suffix2750 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.l.l T5_5.l.l ([0, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 1207, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 363, 279, 279, 363, 363, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix2750
  | decide +kernel

theorem ok_root_9_0_5_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.l.l T5_5.l.r suffix2750 = some suffix2781 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.l.l T5_5.l.r ([0, 279, 743, 279, 279, 743, 279, 279, 743, 743, 279, 743, 1207, 279, 743, 743, 743, 279, 279, 743, 743, 279, 279, 743, 743, 279, 743, 1207, 743, 279, 743] ++ tail) = some tail from by
      intro tail
      rfl) suffix2781
  | decide +kernel

theorem ok_root_9_0_5_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.l.r T5_5.l.l suffix2781 = some suffix2814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.l.r T5_5.l.l ([0, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix2814
  | decide +kernel

theorem ok_root_9_0_5_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.l.r T5_5.l.r suffix2814 = some suffix2847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.l.r T5_5.l.r ([0, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix2847
  | decide +kernel

theorem ok_root_9_0_5_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_9.l.l T4_0.l.l T5_5.l.l suffix2847 = some suffix2880 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_9.l.l T4_0.l.l T5_5.l.l ([0, 363, 1207, 1207, 1207, 363, 363, 279, 1207, 363, 1207, 1207, 1207, 363, 1207, 1207, 1207, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix2880
  | decide +kernel

theorem ok_root_9_0_5_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_9.l.l T4_0.l.l T5_5.l.r suffix2880 = some suffix2912 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_9.l.l T4_0.l.l T5_5.l.r ([0, 1207, 1207, 1207, 1207, 1207, 1207, 1207, 1207, 1207, 1207, 1207, 1207, 1207, 1207, 1207, 1207, 1207, 1207, 1207, 363, 1207, 1207, 1207, 1207, 1207, 1207, 1207, 363, 1207, 1207, 1207] ++ tail) = some tail from by
      intro tail
      rfl) suffix2912
  | decide +kernel

theorem ok_root_9_0_5_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_9.l.l T4_0.l.r T5_5.l.l suffix2912 = some suffix2945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_9.l.l T4_0.l.r T5_5.l.l ([0, 279, 1207, 279, 279, 279, 279, 279, 279, 1207, 1207, 17, 1207, 1207, 1207, 1207, 1207, 1207, 1207, 279, 279, 279, 279, 279, 279, 1207, 1207, 1207, 1207, 363, 1207, 1207, 1207] ++ tail) = some tail from by
      intro tail
      rfl) suffix2945
  | decide +kernel

theorem ok_root_9_0_5_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_9.l.l T4_0.l.r T5_5.l.r suffix2945 = some suffix2977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_9.l.l T4_0.l.r T5_5.l.r ([0, 1207, 1207, 1207, 2819261859906796670, 279, 1207, 279, 1207, 1207, 1207, 1207, 1207, 1207, 1207, 1207, 1207, 1207, 1207, 1207, 279, 1207, 279, 279, 1207, 1207, 1207, 1207, 1207, 1207, 1207, 1207] ++ tail) = some tail from by
      intro tail
      rfl) suffix2977
  | decide +kernel

theorem ok_root_9_0_5_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_9.l.r T4_0.l.l T5_5.l.l suffix2977 = some suffix3010 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_9.l.r T4_0.l.l T5_5.l.l ([0, 363, 1207, 279, 279, 1207, 1207, 279, 279, 363, 1207, 1207, 1207, 1207, 1207, 1207, 1207, 363, 363, 279, 279, 363, 363, 279, 279, 363, 363, 363, 363, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix3010
  | decide +kernel

theorem ok_root_9_0_5_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_9.l.r T4_0.l.l T5_5.l.r suffix3010 = some suffix3042 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_9.l.r T4_0.l.l T5_5.l.r ([0, 1207, 1207, 1207, 1207, 1207, 1207, 1207, 1207, 1207, 1207, 1207, 1207, 1207, 1207, 1207, 363, 1207, 1207, 1207, 1207, 1207, 1207, 1207, 363, 1207, 1207, 1207, 1207, 1207, 1207, 1207] ++ tail) = some tail from by
      intro tail
      rfl) suffix3042
  | decide +kernel

theorem ok_root_9_0_5_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_9.l.r T4_0.l.r T5_5.l.l suffix3042 = some suffix3075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_9.l.r T4_0.l.r T5_5.l.l ([0, 279, 279, 279, 279, 279, 279, 279, 279, 1207, 1207, 279, 279, 1207, 1207, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 363, 1207, 279, 279, 1207, 279, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix3075
  | decide +kernel

theorem ok_root_9_0_5_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_9.l.r T4_0.l.r T5_5.l.r suffix3075 = some suffix3108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_9.l.r T4_0.l.r T5_5.l.r ([0, 279, 1207, 279, 279, 279, 279, 279, 279, 1207, 1207, 279, 1207, 1207, 1207, 279, 1207, 279, 279, 279, 279, 279, 279, 279, 279, 1207, 1207, 279, 1207, 1207, 1207, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix3108
  | decide +kernel

theorem ok_root_9_0_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.r T2_8.l T3_9.l T4_0.l T5_5.l suffix2291 = some suffix3108 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_8.l T3_9.l T4_0.l T5_5.l suffix2292 = some suffix3108
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2585)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2535)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2421)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2356)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2325)
            · exact ok_root_9_0_5_b16_b0
            · exact ok_root_9_0_5_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2389)
            · exact ok_root_9_0_5_b16_b2
            · exact ok_root_9_0_5_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2471)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2454)
            · exact ok_root_9_0_5_b16_b4
            · exact ok_root_9_0_5_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2504)
            · exact ok_root_9_0_5_b16_b6
            · exact ok_root_9_0_5_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2539)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2537)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2536)
            · exact ok_root_9_0_5_b16_b8
            · exact ok_root_9_0_5_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2538)
            · exact ok_root_9_0_5_b16_b10
            · exact ok_root_9_0_5_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2541)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2540)
            · exact ok_root_9_0_5_b16_b12
            · exact ok_root_9_0_5_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2566)
            · exact ok_root_9_0_5_b16_b14
            · exact ok_root_9_0_5_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2847)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2717)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2651)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2618)
            · exact ok_root_9_0_5_b16_b16
            · exact ok_root_9_0_5_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2684)
            · exact ok_root_9_0_5_b16_b18
            · exact ok_root_9_0_5_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2781)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2750)
            · exact ok_root_9_0_5_b16_b20
            · exact ok_root_9_0_5_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2814)
            · exact ok_root_9_0_5_b16_b22
            · exact ok_root_9_0_5_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2977)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2912)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2880)
            · exact ok_root_9_0_5_b16_b24
            · exact ok_root_9_0_5_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2945)
            · exact ok_root_9_0_5_b16_b26
            · exact ok_root_9_0_5_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3042)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3010)
            · exact ok_root_9_0_5_b16_b28
            · exact ok_root_9_0_5_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3075)
            · exact ok_root_9_0_5_b16_b30
            · exact ok_root_9_0_5_b16_b31

theorem ok_root_9_0_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.r T2_8.l T3_9.l T4_0.l T5_5.r suffix3108 = some suffix3191 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.r T2_8.l T3_9.l T4_0.l T5_5.r ([0, 6636305586163582, 1131115987841171262, 21, 0, 21, 743, 743, 743, 743, 743, 743, 21, 240480781453799326, 1522779621111950926, 21, 6196843891453790, 735831834327506942, 834946073431646094, 1865368857451961942, 1739632869610888702, 7233294128230118, 0, 743, 743, 279, 743, 743, 279, 743, 743, 743, 279, 743, 743, 279, 743, 743, 743, 279, 743, 279, 279, 743, 743, 743, 279, 743, 743, 743, 279, 743, 735919370756169614, 951609178182000638, 1963621963339423742, 1820218675018342118, 6925958457479038, 0, 1207, 1207, 1379182836485177342, 1207, 1207, 21, 1207, 1207, 1207, 1207, 743, 743, 743, 1207, 743, 1207, 279, 743, 1207, 1207, 1207, 1207, 1207, 1207, 789602376884715518] ++ tail) = some tail from by
      intro tail
      rfl) suffix3191
  | decide +kernel

theorem ok_root_9_0_5_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.r.l T5_5.l.l suffix3192 = some suffix3208 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.r.l T5_5.l.l ([0, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix3208
  | decide +kernel

theorem ok_root_9_0_5_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.r.l T5_5.l.r suffix3208 = some suffix3228 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.r.l T5_5.l.r ([0, 279, 13, 279, 2999467717680695586, 279, 279, 3224585594794375698, 279, 17, 279, 279, 279, 279, 279, 17, 279, 279, 279, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3228
  | decide +kernel

theorem ok_root_9_0_5_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.r.r T5_5.l.l suffix3228 = some suffix3228 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.r.r T5_5.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3228
  | decide +kernel

theorem ok_root_9_0_5_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.r.r T5_5.l.r suffix3228 = some suffix3229 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.r.r T5_5.l.r ([3706470274198046002] ++ tail) = some tail from by
      intro tail
      rfl) suffix3229
  | decide +kernel

theorem ok_root_9_0_5_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.r.l T5_5.l.l suffix3229 = some suffix3254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.r.l T5_5.l.l ([0, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix3254
  | decide +kernel

theorem ok_root_9_0_5_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.r.l T5_5.l.r suffix3254 = some suffix3281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.r.l T5_5.l.r ([0, 279, 279, 279, 279, 279, 279, 279, 2459660284091492610, 279, 5154062726518218, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix3281
  | decide +kernel

theorem ok_root_9_0_5_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.r.r T5_5.l.l suffix3281 = some suffix3282 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.r.r T5_5.l.l ([3716730104491282438] ++ tail) = some tail from by
      intro tail
      rfl) suffix3282
  | decide +kernel

theorem ok_root_9_0_5_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.r.r T5_5.l.r suffix3282 = some suffix3283 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.r.r T5_5.l.r ([1540239099446948358] ++ tail) = some tail from by
      intro tail
      rfl) suffix3283
  | decide +kernel

theorem ok_root_9_0_5_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.r.l T5_5.l.l suffix3283 = some suffix3284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.r.l T5_5.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3284
  | decide +kernel

theorem ok_root_9_0_5_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.r.l T5_5.l.r suffix3284 = some suffix3285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.r.l T5_5.l.r ([3071463275379222642] ++ tail) = some tail from by
      intro tail
      rfl) suffix3285
  | decide +kernel

theorem ok_root_9_0_5_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.r.r T5_5.l.l suffix3285 = some suffix3285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.r.r T5_5.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3285
  | decide +kernel

theorem ok_root_9_0_5_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.r.r T5_5.l.r suffix3285 = some suffix3285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.r.r T5_5.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3285
  | decide +kernel

theorem ok_root_9_0_5_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.r.l T5_5.l.l suffix3285 = some suffix3293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.r.l T5_5.l.l ([0, 279, 279, 279, 279, 279, 5, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix3293
  | decide +kernel

theorem ok_root_9_0_5_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.r.l T5_5.l.r suffix3293 = some suffix3303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.r.l T5_5.l.r ([0, 279, 279, 279, 17, 279, 279, 279, 279, 1207] ++ tail) = some tail from by
      intro tail
      rfl) suffix3303
  | decide +kernel

theorem ok_root_9_0_5_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.r.r T5_5.l.l suffix3303 = some suffix3304 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.r.r T5_5.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3304
  | decide +kernel

theorem ok_root_9_0_5_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.r.r T5_5.l.r suffix3304 = some suffix3305 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.r.r T5_5.l.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3305
  | decide +kernel

theorem ok_root_9_0_5_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.r.l T5_5.l.l suffix3305 = some suffix3337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.r.l T5_5.l.l ([0, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix3337
  | decide +kernel

theorem ok_root_9_0_5_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.r.l T5_5.l.r suffix3337 = some suffix3370 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.r.l T5_5.l.r ([0, 279, 279, 279, 3580369510677117194, 279, 279, 279, 279, 279, 3224585440359889610, 279, 17, 279, 279, 279, 279, 279, 279, 279, 3652426903249631650, 279, 279, 279, 279, 279, 3305649993603701578, 279, 17, 279, 279, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix3370
  | decide +kernel

theorem ok_root_9_0_5_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.r.r T5_5.l.l suffix3370 = some suffix3371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.r.r T5_5.l.l ([4427045755343413646] ++ tail) = some tail from by
      intro tail
      rfl) suffix3371
  | decide +kernel

theorem ok_root_9_0_5_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.r.r T5_5.l.r suffix3371 = some suffix3372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.r.r T5_5.l.r ([3778527563842078354] ++ tail) = some tail from by
      intro tail
      rfl) suffix3372
  | decide +kernel

theorem ok_root_9_0_5_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.r.l T5_5.l.l suffix3372 = some suffix3405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.r.l T5_5.l.l ([0, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix3405
  | decide +kernel

theorem ok_root_9_0_5_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.r.l T5_5.l.r suffix3405 = some suffix3438 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.r.l T5_5.l.r ([0, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix3438
  | decide +kernel

theorem ok_root_9_0_5_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.r.r T5_5.l.l suffix3438 = some suffix3439 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.r.r T5_5.l.l ([4058840511068086278] ++ tail) = some tail from by
      intro tail
      rfl) suffix3439
  | decide +kernel

theorem ok_root_9_0_5_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.r.r T5_5.l.r suffix3439 = some suffix3460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.r.r T5_5.l.r ([0, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix3460
  | decide +kernel

theorem ok_root_9_0_5_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_9.l.l T4_0.r.l T5_5.l.l suffix3460 = some suffix3461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_9.l.l T4_0.r.l T5_5.l.l ([3688455935113922034] ++ tail) = some tail from by
      intro tail
      rfl) suffix3461
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_08
