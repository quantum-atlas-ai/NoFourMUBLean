import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell07_09.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_10_1_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.l.r T5_1.l.r suffix1371 = some suffix1387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.l.r T5_1.l.r ([0, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127] ++ tail) = some tail from by
      intro tail
      rfl) suffix1387
  | decide +kernel

theorem ok_root_1_10_1_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.r T3_1.r.r T4_10.l.l T5_1.l.l suffix1387 = some suffix1387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.r T3_1.r.r T4_10.l.l T5_1.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1387
  | decide +kernel

theorem ok_root_1_10_1_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.r T3_1.r.r T4_10.l.l T5_1.l.r suffix1387 = some suffix1388 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.r T3_1.r.r T4_10.l.l T5_1.l.r ([3072909692536625714] ++ tail) = some tail from by
      intro tail
      rfl) suffix1388
  | decide +kernel

theorem ok_root_1_10_1_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.r T3_1.r.r T4_10.l.r T5_1.l.l suffix1388 = some suffix1389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.r T3_1.r.r T4_10.l.r T5_1.l.l ([3288110322031795286] ++ tail) = some tail from by
      intro tail
      rfl) suffix1389
  | decide +kernel

theorem ok_root_1_10_1_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.r T3_1.r.r T4_10.l.r T5_1.l.r suffix1389 = some suffix1390 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.r T3_1.r.r T4_10.l.r T5_1.l.r ([654257795683597922] ++ tail) = some tail from by
      intro tail
      rfl) suffix1390
  | decide +kernel

theorem ok_root_1_10_1_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.l T3_1.r.l T4_10.l.l T5_1.l.l suffix1390 = some suffix1395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.l T3_1.r.l T4_10.l.l T5_1.l.l ([0, 399, 399, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix1395
  | decide +kernel

theorem ok_root_1_10_1_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.l T3_1.r.l T4_10.l.l T5_1.l.r suffix1395 = some suffix1411 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.l T3_1.r.l T4_10.l.l T5_1.l.r ([0, 399, 9004838584413550, 399, 127, 399, 512639580684426370, 399, 399, 127, 399, 250850354575449958, 399, 864653118872276990, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix1411
  | decide +kernel

theorem ok_root_1_10_1_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.l T3_1.r.l T4_10.l.r T5_1.l.l suffix1411 = some suffix1422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.l T3_1.r.l T4_10.l.r T5_1.l.l ([0, 399, 127, 399, 399, 399, 315, 399, 399, 399, 315] ++ tail) = some tail from by
      intro tail
      rfl) suffix1422
  | decide +kernel

theorem ok_root_1_10_1_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.l T3_1.r.l T4_10.l.r T5_1.l.r suffix1422 = some suffix1452 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.l T3_1.r.l T4_10.l.r T5_1.l.r ([0, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 399, 1062512091498975230, 315, 127, 399, 399, 315, 127, 127, 399, 1070236535385210878, 399, 127] ++ tail) = some tail from by
      intro tail
      rfl) suffix1452
  | decide +kernel

theorem ok_root_1_10_1_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.l T3_1.r.r T4_10.l.l T5_1.l.l suffix1452 = some suffix1453 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.l T3_1.r.r T4_10.l.l T5_1.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1453
  | decide +kernel

theorem ok_root_1_10_1_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.l T3_1.r.r T4_10.l.l T5_1.l.r suffix1453 = some suffix1466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.l T3_1.r.r T4_10.l.l T5_1.l.r ([0, 399, 399, 399, 399, 399, 399, 399, 5, 399, 399, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix1466
  | decide +kernel

theorem ok_root_1_10_1_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.l T3_1.r.r T4_10.l.r T5_1.l.l suffix1466 = some suffix1467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.l T3_1.r.r T4_10.l.r T5_1.l.l ([3460139893445892898] ++ tail) = some tail from by
      intro tail
      rfl) suffix1467
  | decide +kernel

theorem ok_root_1_10_1_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.l T3_1.r.r T4_10.l.r T5_1.l.r suffix1467 = some suffix1499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.l T3_1.r.r T4_10.l.r T5_1.l.r ([0, 399, 399, 315, 127, 399, 399, 315, 315, 399, 127, 127, 127, 399, 399, 399, 399, 399, 399, 315, 315, 399, 399, 399, 315, 399, 399, 399, 399, 399, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix1499
  | decide +kernel

theorem ok_root_1_10_1_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.r T3_1.r.l T4_10.l.l T5_1.l.l suffix1499 = some suffix1499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.r T3_1.r.l T4_10.l.l T5_1.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1499
  | decide +kernel

theorem ok_root_1_10_1_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.r T3_1.r.l T4_10.l.l T5_1.l.r suffix1499 = some suffix1500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.r T3_1.r.l T4_10.l.l T5_1.l.r ([1740142707726098038] ++ tail) = some tail from by
      intro tail
      rfl) suffix1500
  | decide +kernel

theorem ok_root_1_10_1_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.r T3_1.r.l T4_10.l.r T5_1.l.l suffix1500 = some suffix1500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.r T3_1.r.l T4_10.l.r T5_1.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1500
  | decide +kernel

theorem ok_root_1_10_1_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.r T3_1.r.l T4_10.l.r T5_1.l.r suffix1500 = some suffix1501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.r T3_1.r.l T4_10.l.r T5_1.l.r ([2036878733763371006] ++ tail) = some tail from by
      intro tail
      rfl) suffix1501
  | decide +kernel

theorem ok_root_1_10_1_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.r T3_1.r.r T4_10.l.l T5_1.l.l suffix1501 = some suffix1501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.r T3_1.r.r T4_10.l.l T5_1.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1501
  | decide +kernel

theorem ok_root_1_10_1_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.r T3_1.r.r T4_10.l.l T5_1.l.r suffix1501 = some suffix1502 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.r T3_1.r.r T4_10.l.l T5_1.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1502
  | decide +kernel

theorem ok_root_1_10_1_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.r T3_1.r.r T4_10.l.r T5_1.l.l suffix1502 = some suffix1503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.r T3_1.r.r T4_10.l.r T5_1.l.l ([3306608393711524858] ++ tail) = some tail from by
      intro tail
      rfl) suffix1503
  | decide +kernel

theorem ok_root_1_10_1_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.r T3_1.r.r T4_10.l.r T5_1.l.r suffix1503 = some suffix1504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.r T3_1.r.r T4_10.l.r T5_1.l.r ([3289082332606110498] ++ tail) = some tail from by
      intro tail
      rfl) suffix1504
  | decide +kernel

theorem ok_root_1_10_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_1.r.v).add T4_10.l.v).add T5_1.l.v) T1_7.r T2_9.l T3_1.r T4_10.l T5_1.l suffix1200 = some suffix1504 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.r T2_9.l T3_1.r T4_10.l T5_1.l suffix1201 = some suffix1504
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1390)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1369)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1310)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1221)
            · exact ok_root_1_10_1_b20_b0
            · exact ok_root_1_10_1_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1277)
            · exact ok_root_1_10_1_b20_b2
            · exact ok_root_1_10_1_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1311)
            · exact ok_root_1_10_1_b20_b4
            · exact ok_root_1_10_1_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1336)
            · exact ok_root_1_10_1_b20_b6
            · exact ok_root_1_10_1_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1387)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1370)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1369)
            · exact ok_root_1_10_1_b20_b8
            · exact ok_root_1_10_1_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1371)
            · exact ok_root_1_10_1_b20_b10
            · exact ok_root_1_10_1_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1388)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1387)
            · exact ok_root_1_10_1_b20_b12
            · exact ok_root_1_10_1_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1389)
            · exact ok_root_1_10_1_b20_b14
            · exact ok_root_1_10_1_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1499)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1452)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1411)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1395)
            · exact ok_root_1_10_1_b20_b16
            · exact ok_root_1_10_1_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1422)
            · exact ok_root_1_10_1_b20_b18
            · exact ok_root_1_10_1_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1466)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1453)
            · exact ok_root_1_10_1_b20_b20
            · exact ok_root_1_10_1_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1467)
            · exact ok_root_1_10_1_b20_b22
            · exact ok_root_1_10_1_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1501)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1500)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1499)
            · exact ok_root_1_10_1_b20_b24
            · exact ok_root_1_10_1_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1500)
            · exact ok_root_1_10_1_b20_b26
            · exact ok_root_1_10_1_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1502)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1501)
            · exact ok_root_1_10_1_b20_b28
            · exact ok_root_1_10_1_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1503)
            · exact ok_root_1_10_1_b20_b30
            · exact ok_root_1_10_1_b20_b31

theorem ok_root_1_10_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_1.r.v).add T4_10.l.v).add T5_1.r.v) T1_7.r T2_9.l T3_1.r T4_10.l T5_1.r suffix1504 = some suffix1685 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_1.r.v).add T4_10.l.v).add T5_1.r.v) T1_7.r T2_9.l T3_1.r T4_10.l T5_1.r ([0, 0, 127, 127, 84719567872092134, 127, 127, 127, 127, 21, 127, 8597994010306942, 127, 127, 127, 127, 1152920676171170946, 0, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 1769596976307103162, 0, 127, 13, 127, 4015121354633254282, 4078162996147262890, 4268141407618847502, 4095886969245013554, 3861567778691487498, 5, 0, 127, 127, 127, 127, 4194931071088858594, 13, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 4140887815430870602, 4357553461731005586, 127, 127, 127, 127, 127, 127, 3996490989479925562, 13, 127, 127, 3565795369583965338, 7506432691194506, 7023278238735674, 27021000871258034, 2938497006902974586, 0, 127, 127, 127, 127, 127, 127, 127, 3879142158137038850, 127, 127, 127, 3029405219688912522, 1787928472635652658, 1706863292646467226, 0, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 630031648117571582, 127, 706822167177797630, 3183639341319865570, 127, 127, 127, 615971635136376830, 3120589187054392826, 127, 127, 2165781565896689546, 1048493903654689154, 3466777596258162122, 0, 127, 4376306963219256262, 127, 127, 4086862160540473002, 4285478198210204962, 315, 4366578235840927010, 127, 127, 127, 127, 5, 4105026161250145834, 127, 127, 4042151627962980058, 4322237259177792658, 315, 315, 399, 5, 315, 4294529369168156058, 3825547623037671442, 4015455640003548722, 127, 127, 5, 5, 3942456529831073778, 4105034940037469866, 3736975998290409074, 584543569033829734, 1043580773564882942, 1044719789389031858, 3064747020653697338, 651104330740407862, 3254672912761755690] ++ tail) = some tail from by
      intro tail
      rfl) suffix1685
  | decide +kernel

theorem ok_root_1_10_1_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.r.l T5_1.l.l suffix1686 = some suffix1713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.r.l T5_1.l.l ([0, 127, 127, 2080669113198907046, 127, 2954368394080132406, 127, 547, 127, 127, 127, 127, 2774224211542891822, 127, 2729188172286065966, 127, 315, 127, 127, 315, 127, 315, 127, 127, 1, 127, 127] ++ tail) = some tail from by
      intro tail
      rfl) suffix1713
  | decide +kernel

theorem ok_root_1_10_1_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.r.l T5_1.l.r suffix1713 = some suffix1746 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.r.l T5_1.l.r ([0, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127] ++ tail) = some tail from by
      intro tail
      rfl) suffix1746
  | decide +kernel

theorem ok_root_1_10_1_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.r.r T5_1.l.l suffix1746 = some suffix1762 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.r.r T5_1.l.l ([0, 2107690693724614302, 127, 2071661741885656942, 2846281874115755342, 315, 547, 127, 17, 2810253008410934598, 17, 315, 2891317861774261662, 315, 315, 2855288987496283550] ++ tail) = some tail from by
      intro tail
      rfl) suffix1762
  | decide +kernel

theorem ok_root_1_10_1_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.r.r T5_1.l.r suffix1762 = some suffix1794 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.r.r T5_1.l.r ([0, 127, 127, 2567915888270020606, 127, 127, 127, 315, 127, 127, 127, 127, 127, 127, 127, 2972382714991050126, 127, 127, 127, 315, 127, 127, 127, 315, 127, 127, 127, 127, 127, 127, 3035433075372432918, 127] ++ tail) = some tail from by
      intro tail
      rfl) suffix1794
  | decide +kernel

theorem ok_root_1_10_1_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.r.l T5_1.l.l suffix1794 = some suffix1795 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.r.l T5_1.l.l ([3626082771123837958] ++ tail) = some tail from by
      intro tail
      rfl) suffix1795
  | decide +kernel

theorem ok_root_1_10_1_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.r.l T5_1.l.r suffix1795 = some suffix1828 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.r.l T5_1.l.r ([0, 127, 127, 127, 127, 547, 127, 315, 127, 127, 127, 127, 127, 127, 127, 547, 127, 127, 127, 127, 127, 315, 127, 315, 127, 127, 127, 127, 127, 3770488299123120578, 127, 547, 127] ++ tail) = some tail from by
      intro tail
      rfl) suffix1828
  | decide +kernel

theorem ok_root_1_10_1_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.r.r T5_1.l.l suffix1828 = some suffix1829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.r.r T5_1.l.l ([3796797421690821918] ++ tail) = some tail from by
      intro tail
      rfl) suffix1829
  | decide +kernel

theorem ok_root_1_10_1_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.r.r T5_1.l.r suffix1829 = some suffix1862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.r.r T5_1.l.r ([0, 127, 127, 547, 315, 547, 315, 547, 547, 127, 127, 547, 127, 547, 127, 547, 547, 315, 127, 315, 315, 315, 315, 315, 315, 127, 127, 3697559750469229662, 127, 547, 127, 547, 547] ++ tail) = some tail from by
      intro tail
      rfl) suffix1862
  | decide +kernel

theorem ok_root_1_10_1_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.r.l T5_1.l.l suffix1862 = some suffix1863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.r.l T5_1.l.l ([2323864076781039286] ++ tail) = some tail from by
      intro tail
      rfl) suffix1863
  | decide +kernel

theorem ok_root_1_10_1_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.r.l T5_1.l.r suffix1863 = some suffix1883 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.r.l T5_1.l.r ([0, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127] ++ tail) = some tail from by
      intro tail
      rfl) suffix1883
  | decide +kernel

theorem ok_root_1_10_1_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.r.r T5_1.l.l suffix1883 = some suffix1884 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.r.r T5_1.l.l ([2522022417154895446] ++ tail) = some tail from by
      intro tail
      rfl) suffix1884
  | decide +kernel

theorem ok_root_1_10_1_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.r.r T5_1.l.r suffix1884 = some suffix1897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.r.r T5_1.l.r ([0, 127, 127, 127, 127, 2729188094834208094, 127, 127, 127, 127, 127, 127, 127] ++ tail) = some tail from by
      intro tail
      rfl) suffix1897
  | decide +kernel

theorem ok_root_1_10_1_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.r T3_1.r.r T4_10.r.l T5_1.l.l suffix1897 = some suffix1898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.r T3_1.r.r T4_10.r.l T5_1.l.l ([3422743347582786894] ++ tail) = some tail from by
      intro tail
      rfl) suffix1898
  | decide +kernel

theorem ok_root_1_10_1_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.r T3_1.r.r T4_10.r.l T5_1.l.r suffix1898 = some suffix1899 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.r T3_1.r.r T4_10.r.l T5_1.l.r ([1423700146520690686] ++ tail) = some tail from by
      intro tail
      rfl) suffix1899
  | decide +kernel

theorem ok_root_1_10_1_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.r T3_1.r.r T4_10.r.r T5_1.l.l suffix1899 = some suffix1900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.r.l T2_9.l.r T3_1.r.r T4_10.r.r T5_1.l.l ([3314656767380036902] ++ tail) = some tail from by
      intro tail
      rfl) suffix1900
  | decide +kernel

theorem ok_root_1_10_1_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.r T3_1.r.r T4_10.r.r T5_1.l.r suffix1900 = some suffix1901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.r.l T2_9.l.r T3_1.r.r T4_10.r.r T5_1.l.r ([3760619237043871110] ++ tail) = some tail from by
      intro tail
      rfl) suffix1901
  | decide +kernel

theorem ok_root_1_10_1_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.l T3_1.r.l T4_10.r.l T5_1.l.l suffix1901 = some suffix1902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.l T3_1.r.l T4_10.r.l T5_1.l.l ([3126243810154446846] ++ tail) = some tail from by
      intro tail
      rfl) suffix1902
  | decide +kernel

theorem ok_root_1_10_1_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.l T3_1.r.l T4_10.r.l T5_1.l.r suffix1902 = some suffix1925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.l T3_1.r.l T4_10.r.l T5_1.l.r ([0, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 315, 127, 315, 127, 127, 127] ++ tail) = some tail from by
      intro tail
      rfl) suffix1925
  | decide +kernel

theorem ok_root_1_10_1_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.l T3_1.r.l T4_10.r.r T5_1.l.l suffix1925 = some suffix1926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.l T3_1.r.l T4_10.r.r T5_1.l.l ([3216210137623240702] ++ tail) = some tail from by
      intro tail
      rfl) suffix1926
  | decide +kernel

theorem ok_root_1_10_1_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.l T3_1.r.l T4_10.r.r T5_1.l.r suffix1926 = some suffix1927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.l T3_1.r.l T4_10.r.r T5_1.l.r ([3473993248455434238] ++ tail) = some tail from by
      intro tail
      rfl) suffix1927
  | decide +kernel

theorem ok_root_1_10_1_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.l T3_1.r.r T4_10.r.l T5_1.l.l suffix1927 = some suffix1928 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.l T3_1.r.r T4_10.r.l T5_1.l.l ([3590502424315436010] ++ tail) = some tail from by
      intro tail
      rfl) suffix1928
  | decide +kernel

theorem ok_root_1_10_1_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.l T3_1.r.r T4_10.r.l T5_1.l.r suffix1928 = some suffix1961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.l T3_1.r.r T4_10.r.l T5_1.l.r ([0, 127, 127, 315, 127, 315, 315, 315, 315, 127, 127, 127, 127, 399, 127, 315, 127, 315, 315, 315, 315, 315, 315, 315, 315, 315, 127, 315, 127, 399, 315, 315, 315] ++ tail) = some tail from by
      intro tail
      rfl) suffix1961
  | decide +kernel

theorem ok_root_1_10_1_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.l T3_1.r.r T4_10.r.r T5_1.l.l suffix1961 = some suffix1962 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.l T3_1.r.r T4_10.r.r T5_1.l.l ([3734318596617149654] ++ tail) = some tail from by
      intro tail
      rfl) suffix1962
  | decide +kernel

theorem ok_root_1_10_1_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.l T3_1.r.r T4_10.r.r T5_1.l.r suffix1962 = some suffix1963 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.l T3_1.r.r T4_10.r.r T5_1.l.r ([3933123737074801634] ++ tail) = some tail from by
      intro tail
      rfl) suffix1963
  | decide +kernel

theorem ok_root_1_10_1_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.r T3_1.r.l T4_10.r.l T5_1.l.l suffix1963 = some suffix1963 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.r T3_1.r.l T4_10.r.l T5_1.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1963
  | decide +kernel

theorem ok_root_1_10_1_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.r T3_1.r.l T4_10.r.l T5_1.l.r suffix1963 = some suffix1966 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.r T3_1.r.l T4_10.r.l T5_1.l.r ([0, 127, 127] ++ tail) = some tail from by
      intro tail
      rfl) suffix1966
  | decide +kernel

theorem ok_root_1_10_1_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.r T3_1.r.l T4_10.r.r T5_1.l.l suffix1966 = some suffix1966 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.r T3_1.r.l T4_10.r.r T5_1.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1966
  | decide +kernel

theorem ok_root_1_10_1_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.r T3_1.r.l T4_10.r.r T5_1.l.r suffix1966 = some suffix1967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.r T3_1.r.l T4_10.r.r T5_1.l.r ([2793039018501054462] ++ tail) = some tail from by
      intro tail
      rfl) suffix1967
  | decide +kernel

theorem ok_root_1_10_1_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.r T3_1.r.r T4_10.r.l T5_1.l.l suffix1967 = some suffix1968 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.r T3_1.r.r T4_10.r.l T5_1.l.l ([3441311788006644966] ++ tail) = some tail from by
      intro tail
      rfl) suffix1968
  | decide +kernel

theorem ok_root_1_10_1_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.r T3_1.r.r T4_10.r.l T5_1.l.r suffix1968 = some suffix1969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.r T3_1.r.r T4_10.r.l T5_1.l.r ([3473413300761402374] ++ tail) = some tail from by
      intro tail
      rfl) suffix1969
  | decide +kernel

theorem ok_root_1_10_1_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.r T3_1.r.r T4_10.r.r T5_1.l.l suffix1969 = some suffix1970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.r.r T2_9.l.r T3_1.r.r T4_10.r.r T5_1.l.l ([3598436431988530718] ++ tail) = some tail from by
      intro tail
      rfl) suffix1970
  | decide +kernel

theorem ok_root_1_10_1_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.r T3_1.r.r T4_10.r.r T5_1.l.r suffix1970 = some suffix1971 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_9.l.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.r.r T2_9.l.r T3_1.r.r T4_10.r.r T5_1.l.r ([3698219512382889262] ++ tail) = some tail from by
      intro tail
      rfl) suffix1971
  | decide +kernel

theorem ok_root_1_10_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_1.r.v).add T4_10.r.v).add T5_1.l.v) T1_7.r T2_9.l T3_1.r T4_10.r T5_1.l suffix1685 = some suffix1971 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.r T2_9.l T3_1.r T4_10.r T5_1.l suffix1686 = some suffix1971
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1901)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1862)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1794)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1746)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1713)
            · exact ok_root_1_10_1_b22_b0
            · exact ok_root_1_10_1_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1762)
            · exact ok_root_1_10_1_b22_b2
            · exact ok_root_1_10_1_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1828)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1795)
            · exact ok_root_1_10_1_b22_b4
            · exact ok_root_1_10_1_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1829)
            · exact ok_root_1_10_1_b22_b6
            · exact ok_root_1_10_1_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1897)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1883)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1863)
            · exact ok_root_1_10_1_b22_b8
            · exact ok_root_1_10_1_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1884)
            · exact ok_root_1_10_1_b22_b10
            · exact ok_root_1_10_1_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1899)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1898)
            · exact ok_root_1_10_1_b22_b12
            · exact ok_root_1_10_1_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1900)
            · exact ok_root_1_10_1_b22_b14
            · exact ok_root_1_10_1_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1963)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1927)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1925)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1902)
            · exact ok_root_1_10_1_b22_b16
            · exact ok_root_1_10_1_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1926)
            · exact ok_root_1_10_1_b22_b18
            · exact ok_root_1_10_1_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1928)
            · exact ok_root_1_10_1_b22_b20
            · exact ok_root_1_10_1_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1962)
            · exact ok_root_1_10_1_b22_b22
            · exact ok_root_1_10_1_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1967)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1966)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1963)
            · exact ok_root_1_10_1_b22_b24
            · exact ok_root_1_10_1_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1966)
            · exact ok_root_1_10_1_b22_b26
            · exact ok_root_1_10_1_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1969)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1968)
            · exact ok_root_1_10_1_b22_b28
            · exact ok_root_1_10_1_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1970)
            · exact ok_root_1_10_1_b22_b30
            · exact ok_root_1_10_1_b22_b31

theorem ok_root_1_10_1_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.r.l.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.r.l T5_1.r.l suffix1972 = some suffix2005 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.r.l.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.r.l T5_1.r.l ([0, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127] ++ tail) = some tail from by
      intro tail
      rfl) suffix2005
  | decide +kernel

theorem ok_root_1_10_1_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.r.r.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.r.l T5_1.r.r suffix2005 = some suffix2006 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.r.r.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.r.l T5_1.r.r ([2336478495546484498] ++ tail) = some tail from by
      intro tail
      rfl) suffix2006
  | decide +kernel

theorem ok_root_1_10_1_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.r.l.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.r.r T5_1.r.l suffix2006 = some suffix2031 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.r.l.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.r.r T5_1.r.l ([0, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127] ++ tail) = some tail from by
      intro tail
      rfl) suffix2031
  | decide +kernel

theorem ok_root_1_10_1_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.r.r.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.r.r T5_1.r.r suffix2031 = some suffix2032 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.r.r.v) T1_7.r.l T2_9.l.l T3_1.r.l T4_10.r.r T5_1.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2032
  | decide +kernel

theorem ok_root_1_10_1_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.r.l.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.r.l T5_1.r.l suffix2032 = some suffix2065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.r.l.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.r.l T5_1.r.l ([0, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127] ++ tail) = some tail from by
      intro tail
      rfl) suffix2065
  | decide +kernel

theorem ok_root_1_10_1_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.r.r.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.r.l T5_1.r.r suffix2065 = some suffix2066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.r.r.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.r.l T5_1.r.r ([3601537889693791754] ++ tail) = some tail from by
      intro tail
      rfl) suffix2066
  | decide +kernel

theorem ok_root_1_10_1_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.r.l.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.r.r T5_1.r.l suffix2066 = some suffix2099 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.r.l.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.r.r T5_1.r.l ([0, 127, 127, 127, 127, 127, 127, 547, 547, 127, 127, 127, 127, 127, 127, 547, 127, 127, 127, 127, 127, 127, 127, 315, 315, 127, 127, 127, 127, 127, 127, 127, 127] ++ tail) = some tail from by
      intro tail
      rfl) suffix2099
  | decide +kernel

theorem ok_root_1_10_1_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.r.r.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.r.r T5_1.r.r suffix2099 = some suffix2100 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.r.r.v) T1_7.r.l T2_9.l.l T3_1.r.r T4_10.r.r T5_1.r.r ([3538258444305024810] ++ tail) = some tail from by
      intro tail
      rfl) suffix2100
  | decide +kernel

theorem ok_root_1_10_1_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.r.l.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.r.l T5_1.r.l suffix2100 = some suffix2124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.r.l.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.r.l T5_1.r.l ([0, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127] ++ tail) = some tail from by
      intro tail
      rfl) suffix2124
  | decide +kernel

theorem ok_root_1_10_1_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.r.r.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.r.l T5_1.r.r suffix2124 = some suffix2125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.r.r.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.r.l T5_1.r.r ([1471743584194906330] ++ tail) = some tail from by
      intro tail
      rfl) suffix2125
  | decide +kernel

theorem ok_root_1_10_1_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.r.l.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.r.r T5_1.r.l suffix2125 = some suffix2126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.r.l.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.r.r T5_1.r.l ([2334451185082904454] ++ tail) = some tail from by
      intro tail
      rfl) suffix2126
  | decide +kernel

theorem ok_root_1_10_1_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.r.r.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.r.r T5_1.r.r suffix2126 = some suffix2127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_9.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.r.r.v) T1_7.r.l T2_9.l.r T3_1.r.l T4_10.r.r T5_1.r.r ([2200820673602144626] ++ tail) = some tail from by
      intro tail
      rfl) suffix2127
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_09
