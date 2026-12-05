import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell09_04.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_11_0_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.r.l T5_0.r.r suffix2094 = some suffix2127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.r.l T5_0.r.r ([0, 87, 87, 87, 87, 663, 87, 87, 87, 663, 663, 87, 87, 663, 663, 87, 87, 663, 663, 87, 87, 663, 663, 87, 87, 663, 663, 663, 87, 663, 663, 663, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix2127
  | decide +kernel

theorem ok_root_8_11_0_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.r.r T5_0.r.l suffix2127 = some suffix2158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.r.r T5_0.r.l ([0, 663, 87, 663, 87, 663, 87, 663, 87, 663, 663, 663, 87, 663, 663, 663, 663, 663, 663, 87, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663] ++ tail) = some tail from by
      intro tail
      rfl) suffix2158
  | decide +kernel

theorem ok_root_8_11_0_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.r.r T5_0.r.r suffix2158 = some suffix2191 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.r.r T5_0.r.r ([0, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix2191
  | decide +kernel

theorem ok_root_8_11_0_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_11.r.l T5_0.r.l suffix2191 = some suffix2208 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_11.r.l T5_0.r.l ([0, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663] ++ tail) = some tail from by
      intro tail
      rfl) suffix2208
  | decide +kernel

theorem ok_root_8_11_0_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_11.r.l T5_0.r.r suffix2208 = some suffix2231 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_11.r.l T5_0.r.r ([0, 3897980564328554502, 3907418042588037126, 4518554268829433862, 975, 663, 663, 663, 663, 663, 13, 663, 3961206606366679046, 4330167250001936390, 975, 975, 663, 663, 663, 663, 663, 663, 663] ++ tail) = some tail from by
      intro tail
      rfl) suffix2231
  | decide +kernel

theorem ok_root_8_11_0_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_11.r.r T5_0.r.l suffix2231 = some suffix2236 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_11.r.r T5_0.r.l ([0, 663, 663, 663, 663] ++ tail) = some tail from by
      intro tail
      rfl) suffix2236
  | decide +kernel

theorem ok_root_8_11_0_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_11.r.r T5_0.r.r suffix2236 = some suffix2257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_11.r.r T5_0.r.r ([0, 17, 4608546933833572622, 17, 17, 663, 87, 17, 87, 663, 4473860938183000070, 17, 4608296640034259318, 975, 663, 663, 663, 87, 663, 4608748870637814158, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2257
  | decide +kernel

theorem ok_root_8_11_0_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_11.r.l T5_0.r.l suffix2257 = some suffix2290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_11.r.l T5_0.r.l ([0, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663] ++ tail) = some tail from by
      intro tail
      rfl) suffix2290
  | decide +kernel

theorem ok_root_8_11_0_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_11.r.l T5_0.r.r suffix2290 = some suffix2323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_11.r.l T5_0.r.r ([0, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663] ++ tail) = some tail from by
      intro tail
      rfl) suffix2323
  | decide +kernel

theorem ok_root_8_11_0_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_11.r.r T5_0.r.l suffix2323 = some suffix2352 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_11.r.r T5_0.r.l ([0, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663] ++ tail) = some tail from by
      intro tail
      rfl) suffix2352
  | decide +kernel

theorem ok_root_8_11_0_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_11.r.r T5_0.r.r suffix2352 = some suffix2385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_11.r.r T5_0.r.r ([0, 663, 87, 87, 87, 663, 87, 87, 87, 663, 663, 663, 663, 23, 663, 663, 663, 663, 87, 663, 87, 663, 87, 663, 87, 663, 663, 663, 663, 663, 663, 663, 663] ++ tail) = some tail from by
      intro tail
      rfl) suffix2385
  | decide +kernel

theorem ok_root_8_11_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.r.v).add T4_11.r.v).add T5_0.r.v) T1_9.l T2_4.l T3_8.r T4_11.r T5_0.r suffix1486 = some suffix2385 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_4.l T3_8.r T4_11.r T5_0.r suffix1487 = some suffix2385
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1955)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1747)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1615)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1553)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1520)
            · exact ok_root_8_11_0_b7_b0
            · exact ok_root_8_11_0_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1582)
            · exact ok_root_8_11_0_b7_b2
            · exact ok_root_8_11_0_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1648)
            · exact ok_root_8_11_0_b7_b4
            · exact ok_root_8_11_0_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1714)
            · exact ok_root_8_11_0_b7_b6
            · exact ok_root_8_11_0_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1823)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1772)
            · exact ok_root_8_11_0_b7_b8
            · exact ok_root_8_11_0_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1798)
            · exact ok_root_8_11_0_b7_b10
            · exact ok_root_8_11_0_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1889)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1856)
            · exact ok_root_8_11_0_b7_b12
            · exact ok_root_8_11_0_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1922)
            · exact ok_root_8_11_0_b7_b14
            · exact ok_root_8_11_0_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2191)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2061)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2019)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1986)
            · exact ok_root_8_11_0_b7_b16
            · exact ok_root_8_11_0_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2030)
            · exact ok_root_8_11_0_b7_b18
            · exact ok_root_8_11_0_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2127)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2094)
            · exact ok_root_8_11_0_b7_b20
            · exact ok_root_8_11_0_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2158)
            · exact ok_root_8_11_0_b7_b22
            · exact ok_root_8_11_0_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2257)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2231)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2208)
            · exact ok_root_8_11_0_b7_b24
            · exact ok_root_8_11_0_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2236)
            · exact ok_root_8_11_0_b7_b26
            · exact ok_root_8_11_0_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2323)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2290)
            · exact ok_root_8_11_0_b7_b28
            · exact ok_root_8_11_0_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2352)
            · exact ok_root_8_11_0_b7_b30
            · exact ok_root_8_11_0_b7_b31

theorem ok_root_8_11_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_4.r T3_8.l T4_11.l T5_0.l suffix2385 = some suffix2386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_4.r T3_8.l T4_11.l T5_0.l ([2640343052211713386] ++ tail) = some tail from by
      intro tail
      rfl) suffix2386
  | decide +kernel

theorem ok_root_8_11_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.l.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_4.r T3_8.l T4_11.l T5_0.r suffix2386 = some suffix2387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.l.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_4.r T3_8.l T4_11.l T5_0.r ([3127697755414196862] ++ tail) = some tail from by
      intro tail
      rfl) suffix2387
  | decide +kernel

theorem ok_root_8_11_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_4.r T3_8.l T4_11.r T5_0.l suffix2387 = some suffix2387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_4.r T3_8.l T4_11.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2387
  | decide +kernel

theorem ok_root_8_11_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.l.v).add T4_11.r.v).add T5_0.r.v) T1_9.l T2_4.r T3_8.l T4_11.r T5_0.r suffix2387 = some suffix2388 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.l.v).add T4_11.r.v).add T5_0.r.v) T1_9.l T2_4.r T3_8.l T4_11.r T5_0.r ([4049243346273562814] ++ tail) = some tail from by
      intro tail
      rfl) suffix2388
  | decide +kernel

theorem ok_root_8_11_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.r.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_4.r T3_8.r T4_11.l T5_0.l suffix2388 = some suffix2391 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.r.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_4.r T3_8.r T4_11.l T5_0.l ([0, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2391
  | decide +kernel

theorem ok_root_8_11_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.r.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_4.r T3_8.r T4_11.l T5_0.r suffix2391 = some suffix2400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.r.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_4.r T3_8.r T4_11.l T5_0.r ([0, 5, 5, 5, 13, 5, 13, 2248664420706155246, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2400
  | decide +kernel

theorem ok_root_8_11_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.r.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_4.r T3_8.r T4_11.r T5_0.l suffix2400 = some suffix2405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.r.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_4.r T3_8.r T4_11.r T5_0.l ([0, 2316595081890240242, 2865115538629687082, 2343018644113217674, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2405
  | decide +kernel

theorem ok_root_8_11_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.r.v).add T4_11.r.v).add T5_0.r.v) T1_9.l T2_4.r T3_8.r T4_11.r T5_0.r suffix2405 = some suffix2512 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.r.v).add T4_11.r.v).add T5_0.r.v) T1_9.l T2_4.r T3_8.r T4_11.r T5_0.r ([0, 3352501200095277390, 3537877663407951878, 4346315400703635494, 4005408196850298886, 0, 5, 23, 23, 23, 663, 663, 663, 663, 663, 23, 0, 5, 5, 23, 23, 23, 663, 663, 13, 663, 663, 23, 23, 4206609632124205030, 0, 3528475691496091654, 3528826874454372358, 3906189057070632966, 3816600145893634054, 23, 23, 23, 23, 663, 3744876262543388678, 4320075943217573894, 4140604043840782342, 23, 23, 23, 23, 3474537937314246662, 13, 3969204215900246022, 3861697543112060934, 3843691897192861702, 3725613608025977326, 3969984986487345158, 17, 4608190880391282910, 0, 663, 663, 663, 663, 663, 663, 663, 663, 663, 0, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 3769518499105827354, 0, 663, 663, 663, 4608608703558778918, 663, 663, 663, 663, 663, 663, 663, 4257741331376062470, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 13, 4608687399419457558] ++ tail) = some tail from by
      intro tail
      rfl) suffix2512
  | decide +kernel

theorem ok_root_8_11_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.r T2_4.l T3_8.l T4_11.l T5_0.l suffix2512 = some suffix2513 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.r T2_4.l T3_8.l T4_11.l T5_0.l ([2017618262321072810] ++ tail) = some tail from by
      intro tail
      rfl) suffix2513
  | decide +kernel

theorem ok_root_8_11_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.r.v) T1_9.r T2_4.l T3_8.l T4_11.l T5_0.r suffix2513 = some suffix2516 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.r.v) T1_9.r T2_4.l T3_8.l T4_11.l T5_0.r ([0, 1887013380233407022, 3235941893860460018] ++ tail) = some tail from by
      intro tail
      rfl) suffix2516
  | decide +kernel

theorem ok_root_8_11_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.r T2_4.l T3_8.l T4_11.r T5_0.l suffix2516 = some suffix2516 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.r T2_4.l T3_8.l T4_11.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2516
  | decide +kernel

theorem ok_root_8_11_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.r.v) T1_9.r T2_4.l T3_8.l T4_11.r T5_0.r suffix2516 = some suffix2520 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.r.v) T1_9.r T2_4.l T3_8.l T4_11.r T5_0.r ([0, 17, 3824806151045781154, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2520
  | decide +kernel

theorem ok_root_8_11_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.r.v).add T4_11.l.v).add T5_0.l.v) T1_9.r T2_4.l T3_8.r T4_11.l T5_0.l suffix2520 = some suffix2524 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.r.v).add T4_11.l.v).add T5_0.l.v) T1_9.r T2_4.l T3_8.r T4_11.l T5_0.l ([0, 707178280280342526, 941966225312956414, 510853383108591086] ++ tail) = some tail from by
      intro tail
      rfl) suffix2524
  | decide +kernel

theorem ok_root_8_11_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.r.v).add T4_11.l.v).add T5_0.r.v) T1_9.r T2_4.l T3_8.r T4_11.l T5_0.r suffix2524 = some suffix2533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.r.v).add T4_11.l.v).add T5_0.r.v) T1_9.r T2_4.l T3_8.r T4_11.l T5_0.r ([0, 1004307462397586962, 2407798531660753066, 635980141590380542, 1471555584273124154, 1878247544610356182, 13, 1158124400755511122, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2533
  | decide +kernel

theorem ok_root_8_11_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.r.v).add T4_11.r.v).add T5_0.l.v) T1_9.r T2_4.l T3_8.r T4_11.r T5_0.l suffix2533 = some suffix2539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.r.v).add T4_11.r.v).add T5_0.l.v) T1_9.r T2_4.l T3_8.r T4_11.r T5_0.l ([0, 17, 1441307756004605950, 17, 1918541615126539942, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2539
  | decide +kernel

theorem ok_root_8_11_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.r.v).add T4_11.r.v).add T5_0.r.v) T1_9.r T2_4.l T3_8.r T4_11.r T5_0.r suffix2539 = some suffix2698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.r.v).add T4_11.r.v).add T5_0.r.v) T1_9.r T2_4.l T3_8.r T4_11.r T5_0.r ([0, 1936553585540959322, 0, 975, 663, 975, 663, 975, 663, 975, 663, 975, 17, 3788237102974597562, 0, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 0, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 0, 663, 663, 663, 663, 663, 663, 663, 663, 663, 0, 663, 87, 87, 87, 663, 87, 87, 87, 663, 87, 663, 87, 663, 87, 663, 87, 663, 663, 663, 2857016776049302306, 663, 663, 975, 663, 663, 663, 663, 2571560771892058866, 2652624608531175846, 4292455216869742434, 0, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 0, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 0, 663, 663, 663, 663, 663, 663, 663, 663, 663, 0, 663, 663, 663, 663, 663, 663, 663, 87, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 2407157190323461246, 2982827234483510178, 2450799525049581566, 2731468555937209202, 17, 3387913337344891754] ++ tail) = some tail from by
      intro tail
      rfl) suffix2698
  | decide +kernel

theorem ok_root_8_11_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.r T2_4.r T3_8.l T4_11.l T5_0.l suffix2698 = some suffix2698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.r T2_4.r T3_8.l T4_11.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2698
  | decide +kernel

theorem ok_root_8_11_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.l.v).add T4_11.l.v).add T5_0.r.v) T1_9.r T2_4.r T3_8.l T4_11.l T5_0.r suffix2698 = some suffix2698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.l.v).add T4_11.l.v).add T5_0.r.v) T1_9.r T2_4.r T3_8.l T4_11.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2698
  | decide +kernel

theorem ok_root_8_11_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.r T2_4.r T3_8.l T4_11.r T5_0.l suffix2698 = some suffix2698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.r T2_4.r T3_8.l T4_11.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2698
  | decide +kernel

theorem ok_root_8_11_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.l.v).add T4_11.r.v).add T5_0.r.v) T1_9.r T2_4.r T3_8.l T4_11.r T5_0.r suffix2698 = some suffix2698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.l.v).add T4_11.r.v).add T5_0.r.v) T1_9.r T2_4.r T3_8.l T4_11.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2698
  | decide +kernel

theorem ok_root_8_11_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.r.v).add T4_11.l.v).add T5_0.l.v) T1_9.r T2_4.r T3_8.r T4_11.l T5_0.l suffix2698 = some suffix2699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.r.v).add T4_11.l.v).add T5_0.l.v) T1_9.r T2_4.r T3_8.r T4_11.l T5_0.l ([1991634936808864658] ++ tail) = some tail from by
      intro tail
      rfl) suffix2699
  | decide +kernel

theorem ok_root_8_11_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.r.v).add T4_11.l.v).add T5_0.r.v) T1_9.r T2_4.r T3_8.r T4_11.l T5_0.r suffix2699 = some suffix2702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.r.v).add T4_11.l.v).add T5_0.r.v) T1_9.r T2_4.r T3_8.r T4_11.l T5_0.r ([0, 1624366000168237274, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2702
  | decide +kernel

theorem ok_root_8_11_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.r.v).add T4_11.r.v).add T5_0.l.v) T1_9.r T2_4.r T3_8.r T4_11.r T5_0.l suffix2702 = some suffix2703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.r.v).add T4_11.r.v).add T5_0.l.v) T1_9.r T2_4.r T3_8.r T4_11.r T5_0.l ([2945360171141127182] ++ tail) = some tail from by
      intro tail
      rfl) suffix2703
  | decide +kernel

theorem ok_root_8_11_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.r.v).add T4_11.r.v).add T5_0.r.v) T1_9.r T2_4.r T3_8.r T4_11.r T5_0.r suffix2703 = some suffix2709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.r.v).add T4_11.r.v).add T5_0.r.v) T1_9.r T2_4.r T3_8.r T4_11.r T5_0.r ([0, 3472342070985751274, 2630915828361906902, 3251604529655851918, 3508308833069001342, 3842543395314981482] ++ tail) = some tail from by
      intro tail
      rfl) suffix2709
  | decide +kernel

theorem ok_root_8_11_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_4.v).add T3_8.v).add T4_11.v).add T5_0.v) T1_9 T2_4 T3_8 T4_11 T5_0 suffix741 = some suffix2709 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_4 T3_8 T4_11 T5_0 suffix742 = some suffix2709
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2512)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2385)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix915)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix834)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix762)
            · exact ok_root_8_11_0_b0
            · exact ok_root_8_11_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix836)
            · exact ok_root_8_11_0_b2
            · exact ok_root_8_11_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1364)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1022)
            · exact ok_root_8_11_0_b4
            · exact ok_root_8_11_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1486)
            · exact ok_root_8_11_0_b6
            · exact ok_root_8_11_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2388)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2387)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2386)
            · exact ok_root_8_11_0_b8
            · exact ok_root_8_11_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2387)
            · exact ok_root_8_11_0_b10
            · exact ok_root_8_11_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2400)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2391)
            · exact ok_root_8_11_0_b12
            · exact ok_root_8_11_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2405)
            · exact ok_root_8_11_0_b14
            · exact ok_root_8_11_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2698)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2520)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2516)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2513)
            · exact ok_root_8_11_0_b16
            · exact ok_root_8_11_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2516)
            · exact ok_root_8_11_0_b18
            · exact ok_root_8_11_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2533)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2524)
            · exact ok_root_8_11_0_b20
            · exact ok_root_8_11_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2539)
            · exact ok_root_8_11_0_b22
            · exact ok_root_8_11_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2698)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2698)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2698)
            · exact ok_root_8_11_0_b24
            · exact ok_root_8_11_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2698)
            · exact ok_root_8_11_0_b26
            · exact ok_root_8_11_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2702)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2699)
            · exact ok_root_8_11_0_b28
            · exact ok_root_8_11_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2703)
            · exact ok_root_8_11_0_b30
            · exact ok_root_8_11_0_b31

theorem ok_root_8_11_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.l.v).add T5_1.l.v) T1_9.l T2_4.l T3_8.l T4_11.l T5_1.l suffix2710 = some suffix2713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.l.v).add T5_1.l.v) T1_9.l T2_4.l T3_8.l T4_11.l T5_1.l ([0, 3263623198048526958, 3164368084586751114] ++ tail) = some tail from by
      intro tail
      rfl) suffix2713
  | decide +kernel

theorem ok_root_8_11_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.l.v).add T5_1.r.v) T1_9.l T2_4.l T3_8.l T4_11.l T5_1.r suffix2713 = some suffix2713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.l.v).add T5_1.r.v) T1_9.l T2_4.l T3_8.l T4_11.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2713
  | decide +kernel

theorem ok_root_8_11_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.r.v).add T5_1.l.v) T1_9.l T2_4.l T3_8.l T4_11.r T5_1.l suffix2713 = some suffix2725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.r.v).add T5_1.l.v) T1_9.l T2_4.l T3_8.l T4_11.r T5_1.l ([0, 4060232567056818254, 3601173268127646302, 4608687340970213438, 4123098467341795670, 3790148959577333766, 4104750589595377670, 3798751333240611806, 9, 4158186881270555770, 9, 4015143794065621278] ++ tail) = some tail from by
      intro tail
      rfl) suffix2725
  | decide +kernel

theorem ok_root_8_11_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.r.v).add T5_1.r.v) T1_9.l T2_4.l T3_8.l T4_11.r T5_1.r suffix2725 = some suffix2726 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.r.v).add T5_1.r.v) T1_9.l T2_4.l T3_8.l T4_11.r T5_1.r ([3655286832668639534] ++ tail) = some tail from by
      intro tail
      rfl) suffix2726
  | decide +kernel

theorem ok_root_8_11_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.r.v).add T4_11.l.v).add T5_1.l.v) T1_9.l T2_4.l T3_8.r T4_11.l T5_1.l suffix2726 = some suffix2738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.r.v).add T4_11.l.v).add T5_1.l.v) T1_9.l T2_4.l T3_8.r T4_11.l T5_1.l ([0, 13, 2696451119749997690, 2804440753900848370, 2030239432055424626, 13, 13, 13, 2642223206519227994, 2057041127808108562, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2738
  | decide +kernel

theorem ok_root_8_11_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.r.v).add T4_11.l.v).add T5_1.r.v) T1_9.l T2_4.l T3_8.r T4_11.l T5_1.r suffix2738 = some suffix2739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.r.v).add T4_11.l.v).add T5_1.r.v) T1_9.l T2_4.l T3_8.r T4_11.l T5_1.r ([2705229620577543714] ++ tail) = some tail from by
      intro tail
      rfl) suffix2739
  | decide +kernel

theorem ok_root_8_11_1_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.r.l T5_1.l.l suffix2740 = some suffix2773 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.r.l T5_1.l.l ([0, 87, 87, 87, 87, 87, 87, 87, 87, 3556462726835069054, 3398827943859290590, 87, 87, 87, 3092741498771792622, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 975, 3371700793154634478, 87, 87, 87, 13, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix2773
  | decide +kernel

theorem ok_root_8_11_1_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.r.l T5_1.l.r suffix2773 = some suffix2774 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.r.l T5_1.l.r ([3164544006396855330] ++ tail) = some tail from by
      intro tail
      rfl) suffix2774
  | decide +kernel

theorem ok_root_8_11_1_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.r.r T5_1.l.l suffix2774 = some suffix2807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.r.r T5_1.l.l ([0, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix2807
  | decide +kernel

theorem ok_root_8_11_1_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.r.r T5_1.l.r suffix2807 = some suffix2808 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.r.r T5_1.l.r ([3718134917270045462] ++ tail) = some tail from by
      intro tail
      rfl) suffix2808
  | decide +kernel

theorem ok_root_8_11_1_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.r.l T5_1.l.l suffix2808 = some suffix2841 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.r.l T5_1.l.l ([0, 87, 87, 87, 87, 87, 87, 87, 87, 87, 2759637853958226926, 87, 87, 2111594496241960106, 13, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 13, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix2841
  | decide +kernel

theorem ok_root_8_11_1_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.r.l T5_1.l.r suffix2841 = some suffix2842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.r.l T5_1.l.r ([2705405542647465394] ++ tail) = some tail from by
      intro tail
      rfl) suffix2842
  | decide +kernel

theorem ok_root_8_11_1_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.r.r T5_1.l.l suffix2842 = some suffix2875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.r.r T5_1.l.l ([0, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix2875
  | decide +kernel

theorem ok_root_8_11_1_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.r.r T5_1.l.r suffix2875 = some suffix2908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.r.r T5_1.l.r ([0, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix2908
  | decide +kernel

theorem ok_root_8_11_1_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.r.l T5_1.l.l suffix2908 = some suffix2909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.r.l T5_1.l.l ([3574353980000329966] ++ tail) = some tail from by
      intro tail
      rfl) suffix2909
  | decide +kernel

theorem ok_root_8_11_1_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.r.l T5_1.l.r suffix2909 = some suffix2910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.r.l T5_1.l.r ([3344740767823741590] ++ tail) = some tail from by
      intro tail
      rfl) suffix2910
  | decide +kernel

theorem ok_root_8_11_1_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.r.r T5_1.l.l suffix2910 = some suffix2911 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.r.r T5_1.l.l ([4177124293419196422] ++ tail) = some tail from by
      intro tail
      rfl) suffix2911
  | decide +kernel

theorem ok_root_8_11_1_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.r.r T5_1.l.r suffix2911 = some suffix2912 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.r.r T5_1.l.r ([3835360448650445110] ++ tail) = some tail from by
      intro tail
      rfl) suffix2912
  | decide +kernel

theorem ok_root_8_11_1_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.r.l T5_1.l.l suffix2912 = some suffix2913 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.r.l T5_1.l.l ([2975674296441701206] ++ tail) = some tail from by
      intro tail
      rfl) suffix2913
  | decide +kernel

theorem ok_root_8_11_1_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.r.l T5_1.l.r suffix2913 = some suffix2914 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.r.l T5_1.l.r ([2993600734234510370] ++ tail) = some tail from by
      intro tail
      rfl) suffix2914
  | decide +kernel

theorem ok_root_8_11_1_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.r.r T5_1.l.l suffix2914 = some suffix2947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.r.r T5_1.l.l ([0, 87, 87, 87, 87, 87, 87, 87, 87, 3628213161425854470, 3673486128656973830, 3915986467199688710, 3889289775528157190, 23, 3453064653199704214, 3781159729958387718, 3790491758113783814, 87, 87, 87, 87, 87, 87, 87, 87, 3898367146076012550, 3727449979303149806, 87, 87, 3610505922355036334, 3389847132900287022, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix2947
  | decide +kernel

theorem ok_root_8_11_1_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.r.r T5_1.l.r suffix2947 = some suffix2948 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.r.r T5_1.l.r ([3407720793988309806] ++ tail) = some tail from by
      intro tail
      rfl) suffix2948
  | decide +kernel

theorem ok_root_8_11_1_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.r.l T5_1.l.l suffix2948 = some suffix2949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.r.l T5_1.l.l ([3281268161245521362] ++ tail) = some tail from by
      intro tail
      rfl) suffix2949
  | decide +kernel

theorem ok_root_8_11_1_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.r.l T5_1.l.r suffix2949 = some suffix2950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.r.l T5_1.l.r ([3128365676014118378] ++ tail) = some tail from by
      intro tail
      rfl) suffix2950
  | decide +kernel

theorem ok_root_8_11_1_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.r.r T5_1.l.l suffix2950 = some suffix2981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.r.r T5_1.l.l ([0, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix2981
  | decide +kernel

theorem ok_root_8_11_1_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.r.r T5_1.l.r suffix2981 = some suffix2982 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.r.r T5_1.l.r ([3555741697085384146] ++ tail) = some tail from by
      intro tail
      rfl) suffix2982
  | decide +kernel

theorem ok_root_8_11_1_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.r.l T5_1.l.l suffix2982 = some suffix3014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.r.l T5_1.l.l ([0, 87, 87, 87, 87, 87, 87, 87, 87, 87, 13, 87, 87, 663, 13, 87, 87, 87, 975, 87, 87, 1940017906860435874, 87, 87, 975, 13, 87, 87, 663, 13, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix3014
  | decide +kernel

theorem ok_root_8_11_1_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.r.l T5_1.l.r suffix3014 = some suffix3015 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.r.l T5_1.l.r ([2696240013961086786] ++ tail) = some tail from by
      intro tail
      rfl) suffix3015
  | decide +kernel

theorem ok_root_8_11_1_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.r.r T5_1.l.l suffix3015 = some suffix3048 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.r.r T5_1.l.l ([0, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix3048
  | decide +kernel

theorem ok_root_8_11_1_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.r.r T5_1.l.r suffix3048 = some suffix3049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.r.r T5_1.l.r ([3173269774135179066] ++ tail) = some tail from by
      intro tail
      rfl) suffix3049
  | decide +kernel

theorem ok_root_8_11_1_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_11.r.l T5_1.l.l suffix3049 = some suffix3050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_11.r.l T5_1.l.l ([3452510499758015414] ++ tail) = some tail from by
      intro tail
      rfl) suffix3050
  | decide +kernel

theorem ok_root_8_11_1_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_11.r.l T5_1.l.r suffix3050 = some suffix3051 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_11.r.l T5_1.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3051
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_04
